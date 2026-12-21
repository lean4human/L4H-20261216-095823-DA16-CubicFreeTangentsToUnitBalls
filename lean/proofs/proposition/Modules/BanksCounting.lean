import BanksBranches
import BanksGeneral

namespace Banks

abbrev Idx (m q : ℕ) := Fin (m+1) ⊕ Fin m ⊕ Fin q

variable {n m q : ℕ}

def BankLine (e : Idx m q ≃ Fin n) (c : Fin n → Point61)
    (i j : Fin m) (k : Fin q) (L : Set Point61) : Prop :=
  line61 L ∧
  tangent61 (c (e (.inl i.castSucc))) L ∧
  tangent61 (c (e (.inl i.succ))) L ∧
  tangent61 (c (e (.inr (.inl j)))) L ∧
  tangent61 (c (e (.inr (.inr k)))) L ∧
  (∀ r : Fin (m+1), r ≠ i.castSucc → r ≠ i.succ →
    Disjoint L (ball61 (c (e (.inl r))))) ∧
  (∀ r : Fin m, r ≠ j → Disjoint L (ball61 (c (e (.inr (.inl r)))))) ∧
  (∀ r : Fin q, r ≠ k → Disjoint L (ball61 (c (e (.inr (.inr r))))))

def BankFamily (e : Idx m q ≃ Fin n) (c : Fin n → Point61) : Prop :=
  ∀ (i j : Fin m) (k : Fin q), ∃ L, BankLine e c i j k L

end Banks

namespace Banks

variable {n m q : ℕ} {e : Idx m q ≃ Fin n} {c : Fin n → Point61}
  {i j : Fin m} {k : Fin q} {L : Set Point61}

private theorem finite_free (hg : general61 c) : (free61 c).Finite := by
  let S (I : {I : Finset (Fin n) // I.card = 4}) :=
    {L | line61 L ∧ ∀ r ∈ I.val, tangent61 (c r) L}
  have hS : ∀ I, (S I).Finite := fun I => hg.2.1 _ I.property
  apply (Set.finite_iUnion hS).subset
  rintro L ⟨hl, I, hI, ht, _⟩
  exact Set.mem_iUnion.mpr ⟨⟨I, hI⟩, hl, ht⟩

theorem BankLine.mem_free (h : BankLine e c i j k L) : L ∈ free61 c := by
  obtain ⟨hl, h0, h1, hn, hf, dC, dN, dF⟩ := h
  let I : Finset (Fin n) :=
    {e (.inl i.castSucc), e (.inl i.succ), e (.inr (.inl j)), e (.inr (.inr k))}
  refine ⟨hl, I, ?_, ?_, ?_⟩
  · have hi : i.castSucc ≠ i.succ := by
      intro h
      have hval : i.val = i.val + 1 := congrArg Fin.val h
      omega
    simp [I, Finset.card_insert_of_notMem, hi]
  · intro r hr
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hn
    · exact hf
  · intro r
    obtain ⟨a, rfl⟩ := e.surjective r
    rcases a with a | a | a
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, Equiv.apply_eq_iff_eq,
        Sum.inl.injEq, not_or]
      exact fun ha => dC a ha.1 ha.2.1
    · intro ha
      exact dN a (fun he => ha (by simp [I, he]))
    · intro ha
      exact dF a (fun he => ha (by simp [I, he]))

private theorem meets {a : Point61} (ht : tangent61 a L) :
    ¬ Disjoint L (ball61 a) := by
  obtain ⟨p, ⟨hl, hb⟩, _⟩ := ht
  exact fun hd => Set.disjoint_left.mp hd hl hb

private theorem unique_labels {i' j' : Fin m} {k' : Fin q}
    (h : BankLine e c i j k L) (h' : BankLine e c i' j' k' L) :
    i = i' ∧ j = j' ∧ k = k' := by
  obtain ⟨_, h0, h1, hn, hf, _⟩ := h
  obtain ⟨_, _, _, _, _, dC, dN, dF⟩ := h'
  refine ⟨?_, Classical.byContradiction fun hj => meets hn (dN j hj),
    Classical.byContradiction fun hk => meets hf (dF k hk)⟩
  by_contra hi
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · apply meets h0
    apply dC
    · intro h
      have hv := congrArg Fin.val h
      exact hi (Fin.ext hv)
    · intro h
      have hv : i.val = i'.val + 1 := congrArg Fin.val h
      omega
  · apply meets h1
    apply dC
    · intro h
      have hv : i.val + 1 = i'.val := congrArg Fin.val h
      omega
    · intro h
      have hv : i.val + 1 = i'.val + 1 := congrArg Fin.val h
      omega

theorem count (e : Idx m q ≃ Fin n) (c : Fin n → Point61)
    (hg : general61 c) (h : BankFamily e c) : m*m*q ≤ (free61 c).ncard := by
  classical
  have hs : ∀ a : Fin m × Fin m × Fin q, ∃ L, BankLine e c a.1 a.2.1 a.2.2 L :=
    fun a => h _ _ _
  choose f hf using hs
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := hf a
    rw [hab] at ha
    obtain ⟨hi, hj, hk⟩ := unique_labels ha (hf b)
    exact Prod.ext hi (Prod.ext hj hk)
  have hsub : Set.range f ⊆ free61 c := by
    rintro _ ⟨a, rfl⟩
    exact (hf a).mem_free
  have hle := Set.ncard_le_ncard hsub (finite_free hg)
  rw [Set.ncard_range_of_injective hinj] at hle
  simpa [Nat.card_eq_fintype_card, mul_assoc] using hle

theorem target_of_banks (build : ∀ {n m q : ℕ}, 0 < m → 0 < q →
    ∀ e : Idx m q ≃ Fin n, ∃ c, general61 c ∧ BankFamily e c) :
    wishpool_target_prop := by
  refine ⟨1/216, by norm_num, 6, ?_⟩
  intro n hn
  let m := n / 3
  let q := n - (2*m+1)
  have hm : 0 < m := by omega
  have hq : 0 < q := by omega
  let e : Idx m q ≃ Fin n := Fintype.equivOfCardEq (by
    simp [Idx]
    omega)
  obtain ⟨c, hg, h⟩ := build hm hq e
  refine ⟨c, hg, ?_⟩
  have hm' : n ≤ 6*m := by omega
  have hq' : n ≤ 6*q := by omega
  have hle : n*n*n ≤ 216 * (free61 c).ncard := calc
    n*n*n ≤ (6*m)*(6*m)*(6*q) := Nat.mul_le_mul (Nat.mul_le_mul hm' hm') hq'
    _ = 216*(m*m*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (count e c hg h)
  have hr : (n : ℝ)*n*n ≤ 216 * ((free61 c).ncard : ℝ) := by exact_mod_cast hle
  linarith

end Banks

namespace Banks
noncomputable section
open Filter
open scoped Topology

variable {n m q : ℕ}

private def offset (r : Fin m) : ℝ := 3 * ((r.val : ℝ) + 1)

private theorem offset_separated {r s : Fin m} (h : r ≠ s) :
    3 ≤ |offset r - offset s| := by
  unfold offset
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have step : (r.val : ℝ) + 1 ≤ s.val := by
      exact_mod_cast (show r.val + 1 ≤ s.val from hlt)
    exact le_trans (by linarith) (neg_le_abs _)
  · have step : (s.val : ℝ) + 1 ≤ r.val := by
      exact_mod_cast (show s.val + 1 ≤ r.val from hgt)
    exact le_trans (by linarith) (le_abs_self _)

def layout (t : ℝ) (e : Idx m q ≃ Fin n) (w : Fin n) : Point61 :=
  match e.symm w with
  | .inl r => C t r.val
  | .inr (.inl r) => N t (offset r)
  | .inr (.inr r) => F t (offset r)

private def offsets (m : ℕ) : Finset ℝ :=
  Finset.univ.image (offset (m := m))

private theorem mem_offsets (r : Fin m) : offset r ∈ offsets m :=
  Finset.mem_image_of_mem offset (Finset.mem_univ r)

theorem ready (e : Idx m q ≃ Fin n) (i j : Fin m) (k : Fin q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x j' k' z,
      regular x j' k' t z ∧ system x j' k' (t,z) = 0 ∧
      layout t e (e (.inl i.castSucc)) = C t x ∧
      layout t e (e (.inl i.succ)) = C t (x+1) ∧
      layout t e (e (.inr (.inl j))) = N t j' ∧
      layout t e (e (.inr (.inr k))) = F t k' ∧
      BankLine e (layout t e) i j k (live t z) := by
  have r := branches (offset j) (offset k) true true
  have hv : offset k + sign true ≠ 0 := by
    simp only [offset, sign, ite_true]
    positivity
  obtain ⟨f, h0, ct, h⟩ := lives i.val r hv (offsets m) (offsets q)
  have reg := stable (x := i.val) r h0 ct
  filter_upwards [self_mem_nhdsWithin, h, reg.filter_mono nhdsWithin_le_nhds] with t ht ht' hr
  have pos : 0 < t := ht
  obtain ⟨hits, dc, dn, df⟩ := ht'
  have sol : system i.val (offset j) (offset k) (t, f t) = 0 := by
    simp only [system, Prod.mk_eq_zero]
    exact (contacts pos).mpr hits.2
  obtain ⟨line, hc, hc', hn, hf⟩ := hits
  refine ⟨_, _, _, _, hr, sol, ?_, ?_, ?_, ?_, ?_⟩
  · simp [layout]
  · simp [layout]
  · simp [layout]
  · simp [layout]
  simp only [BankLine, layout, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  refine ⟨line, hc, hc', hn, hf, ?_, ?_, ?_⟩
  · intro w h₁ h₂
    apply dc
    have h₃ : w.val ≠ i.val := fun h => h₁ (Fin.ext h)
    have h₄ : w.val ≠ i.val + 1 := fun h => h₂ (Fin.ext h)
    exact_mod_cast (show w.val < i.val ∨ i.val + 1 < w.val by omega)
  · intro w hw
    exact dn (offset w) (mem_offsets w) (offset_separated hw.symm)
  · intro w hw
    exact df (offset w) (mem_offsets w) (offset_separated hw.symm)

end
end Banks

namespace Banks
open Filter Set
open scoped Topology
variable {n m q : ℕ}

theorem robust (e : Idx m q ≃ Fin n) (i j : Fin m) (k : Fin q) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 (layout t e), ∃ L, BankLine e w i j k L := by
  filter_upwards [self_mem_nhdsWithin, ready e i j k] with t ht data
  obtain ⟨x,u,v,z,reg,sol,ha,hb,hd,he,hL⟩ := data
  obtain ⟨_,_,_,_,_,clearC,clearN,clearF⟩ := hL
  filter_upwards [moves (show 0 < t from ht) reg sol ha hb hd he] with w hw
  obtain ⟨L,line,one,two,three,four,safe⟩ := hw
  exact ⟨L,line,one,two,three,four,fun r hn hm => safe _ (clearC r hn hm),
    fun r hn => safe _ (clearN r hn),fun r hn => safe _ (clearF r hn)⟩

theorem assemble (e : Idx m q ≃ Fin n) :
    ∃ c, general61 c ∧ BankFamily e c := by
  have all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 (layout t e), BankFamily e w := by
    simp only [BankFamily, eventually_all]
    exact robust e
  obtain ⟨t,h⟩ := all.exists
  have d := dense_centers (n:=n)
  obtain ⟨w,hw,ind⟩ := mem_closure_iff_nhds.mp (d (layout t e)) _ h
  exact ⟨w,general_of_indep ind,hw⟩

theorem cubic : wishpool_target_prop := by
  apply target_of_banks
  intro n m q _ _ e
  exact assemble e

end Banks
