import BanksGeometry

namespace Banks
noncomputable section
abbrev Quad := ℝ × ℝ × ℝ × ℝ

def system (x j k : ℝ) (z : ℝ × Quad) : Quad :=
  let (t,A,B,u,v) := z
  (central t A B u v x, slope t A B u v x, near t A B u v j, far t A B u v k)

variable (x j k A B u v a b c d : ℝ)

theorem smooth : ContDiff ℝ 1 (system x j k) := by
  unfold system central slope near far low W
  fun_prop

theorem along :
    HasDerivAt (fun r : ℝ => system x j k ((0,A,B,u,v) + r • ((0,a,b,c,d) : ℝ × Quad)))
      (2*a+2*u*c,2*b+2*v*c+2*u*d,-2*a+2*(u-2*j)*c,2*(v-k)*d) 0 := by
  have lin (z w : ℝ) : HasDerivAt (fun r : ℝ => z+r*w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const w).const_add z)
  have alt : (fun r : ℝ => system x j k ((0,A,B,u,v) + r • ((0,a,b,c,d) : ℝ × Quad))) =
      fun r : ℝ => ((u+r*c)^2+2*(A+r*a),2*(u+r*c)*(v+r*d)+2*(B+r*b),
        (u+r*c-2*j)^2-2*(A+r*a)-2*j^2-1,(v+r*d-k)^2-1) := by
    funext r
    obtain ⟨h1,h2,h3,h4⟩ := initial (A+r*a) (B+r*b) (u+r*c) (v+r*d) x j k
    simp [system,h1,h2,h3,h4]
  rw [alt]
  apply HasDerivAt.prodMk
  · convert ((lin u c).pow 2).add ((lin A a).const_mul 2) using 1
    simp
    ring
  apply HasDerivAt.prodMk
  · convert (((lin u c).const_mul 2).mul (lin v d)).add ((lin B b).const_mul 2) using 1
    simp
    ring
  apply HasDerivAt.prodMk
  · convert (((((lin u c).sub_const (2*j)).pow 2).sub ((lin A a).const_mul 2)).sub_const
      (2*j^2)).sub_const 1 using 1
    simp
    ring
  · convert (((lin v d).sub_const k).pow 2).sub_const 1 using 1
    simp

end
end Banks

namespace Banks
noncomputable section
open Filter
open scoped Topology

variable {u v j k : ℝ}

theorem invert (x A B : ℝ) (r : Root u v j k) :
    (fderiv ℝ (system x j k) (0,A,B,u,v) ∘L
      ContinuousLinearMap.inr ℝ ℝ Quad).IsInvertible := by
  let z : ℝ × Quad := (0,A,B,u,v)
  let L := fderiv ℝ (system x j k) z ∘L ContinuousLinearMap.inr ℝ ℝ Quad
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    rintro ⟨a,b,c,d⟩ ker
    let w : ℝ × Quad := (0,a,b,c,d)
    have path : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z)
    have df : HasFDerivAt (system x j k) (fderiv ℝ (system x j k) z) (z+(0:ℝ) • w) := by
      simpa using ((smooth x j k).differentiable (by decide) z).hasFDerivAt
    have pathD : HasDerivAt (fun t : ℝ => system x j k (z + t • w))
        (fderiv ℝ (system x j k) z w) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) df path rfl
    have h := pathD.unique (along x j k A B u v a b c d)
    change L (a,b,c,d) = _ at h
    rw [ker] at h
    have hz := h.symm
    simp only [Prod.mk_eq_zero] at hz
    obtain ⟨ha,hb,hc,hd⟩ := nonsingular r hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    subst a b c d
    rfl
  have bi := LinearMap.injective_iff_surjective.mp (show Function.Injective L.toLinearMap from inj)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨inj,bi⟩).toContinuousLinearEquiv, rfl⟩

def base (u v : ℝ) : Quad := (-(u^2)/2,-u*v,u,v)

theorem persist (x : ℝ) (r : Root u v j k) :
    ∃ f : ℝ → Quad, f 0 = base u v ∧ ContinuousAt f 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), system x j k (t,f t) = 0 := by
  have sm := (smooth x j k).contDiffAt (x := ((0:ℝ),base u v))
  have inv := invert x (-(u^2)/2) (-u*v) r
  have pn : (1 : WithTop ENat) ≠ 0 := by decide
  refine ⟨sm.implicitFunction pn inv, sm.implicitFunction_apply_self pn inv,
    (sm.contDiffAt_implicitFunction pn inv).continuousAt, ?_⟩
  have h : system x j k (0,base u v) = 0 := by
    obtain ⟨e,f,g,h⟩ := zeros r x
    simp only [base,system,e,f,g,h]
    rfl
  exact (sm.eventually_apply_implicitFunction pn inv).mono fun t ht => ht.trans h

end
end Banks

namespace Banks
open FreeLines Filter Set
open scoped Topology
noncomputable section

def live (t : ℝ) (z : Quad) : Set Point61 :=
  ray (P t z.1 z.2.2.1) (V t z.2.1 z.2.2.2)

def Hits (t x j k : ℝ) (L : Set Point61) : Prop :=
  line61 L ∧ tangent61 (C t x) L ∧ tangent61 (C t (x+1)) L ∧
    tangent61 (N t j) L ∧ tangent61 (F t k) L

def Clear (t x j k : ℝ) (J K : Finset ℝ) (L : Set Point61) : Prop :=
  (∀ y : ℝ, y < x ∨ x+1 < y → Disjoint L (ball61 (C t y))) ∧
  (∀ i ∈ J, 3 ≤ |j-i| → Disjoint L (ball61 (N t i))) ∧
  (∀ l ∈ K, 3 ≤ |k-l| → Disjoint L (ball61 (F t l)))

theorem valid {t x j k : ℝ} {z : Quad} (ht : 0 < t)
    (hv : z.2.2.2 ≠ 0) (eq : system x j k (t,z) = 0) :
    Hits t x j k (live t z) ∧
      ∀ y : ℝ, y < x ∨ x+1 < y → Disjoint (live t z) (ball61 (C t y)) := by
  obtain ⟨A,B,u,v⟩ := z
  simp only [system,Prod.mk_eq_zero] at eq
  exact ⟨⟨⟨_,_,nz t B v,rfl⟩,(contacts ht).mp eq⟩, fun _ h =>
    centralClear ht hv eq.1 eq.2.1 h⟩

variable {u v j k : ℝ}

theorem lives (x : ℝ) (r : Root u v j k) (hv : v ≠ 0) (J K : Finset ℝ) :
    ∃ f : ℝ → Quad, f 0 = base u v ∧ ContinuousAt f 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Hits t x j k (live t (f t)) ∧ Clear t x j k J K (live t (f t)) := by
  obtain ⟨f,h0,cont,sol⟩ := persist x r
  refine ⟨f,h0,cont,?_⟩
  let g := fun i t => near t (f t).1 (f t).2.1 (f t).2.2.1 (f t).2.2.2 i
  let h := fun l t => far t (f t).1 (f t).2.1 (f t).2.2.1 (f t).2.2.2 l
  have goodN : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ J, 3 ≤ |j-i| → 0 < g i t := by
    apply (eventually_all_finset J).mpr
    intro i _
    by_cases sep : 3 ≤ |j-i|
    · have pos : 0 < g i 0 := by
        unfold g
        rw [h0]
        exact (clearance r sep (l:=k-3) (by rw [sub_sub_cancel];norm_num)).1
      have cg : ContinuousAt (g i) 0 := by unfold g near low W; fun_prop
      exact (cg.eventually (lt_mem_nhds pos)).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ he => (sep he).elim
  have goodF : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l ∈ K, 3 ≤ |k-l| → 0 < h l t := by
    apply (eventually_all_finset K).mpr
    intro l _
    by_cases sep : 3 ≤ |k-l|
    · have pos : 0 < h l 0 := by
        unfold h
        rw [h0]
        exact (clearance r (i:=j-3) (by rw [sub_sub_cancel];norm_num) sep).2
      have ch : ContinuousAt (h l) 0 := by unfold h far W; fun_prop
      exact (ch.eventually (lt_mem_nhds pos)).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ he => (sep he).elim
  have nv : ∀ᶠ t in 𝓝 (0:ℝ), (f t).2.2.2 ≠ 0 :=
    cont.snd.snd.snd.eventually_ne (by rw [h0]; exact hv)
  filter_upwards [self_mem_nhdsWithin, (sol.and (nv.and (goodN.and goodF))).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi 0))] with t ht he
  have pos : 0 < t := ht
  obtain ⟨hits,cc⟩ := valid pos he.2.1 he.1
  refine ⟨hits,cc,?_,?_⟩
  · intro i hi sep
    unfold live
    rw [clear (nz _ _ _),near_eq]
    exact mul_pos (by positivity) (he.2.2.1 i hi sep)
  · intro l hl sep
    unfold live
    rw [clear (nz _ _ _),far_eq]
    exact mul_pos (by positivity) (he.2.2.2 l hl sep)

end
end Banks

namespace Banks
noncomputable section
open Filter
open scoped Topology

def regular (x j k t : ℝ) (z : Quad) : Prop :=
  (fderiv ℝ (system x j k) (t,z) ∘L ContinuousLinearMap.inr ℝ ℝ Quad).IsInvertible

theorem stable {x j k u v : ℝ} {f : ℝ → Quad}
    (r : Root u v j k) (zero : f 0 = base u v) (ct : ContinuousAt f 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), regular x j k t (f t) := by
  have start : regular x j k 0 (f 0) := by
    rw [zero]
    exact invert x _ _ r
  let D := fun t => fderiv ℝ (system x j k) (t,f t) ∘L ContinuousLinearMap.inr ℝ ℝ Quad
  have cf : Continuous (fderiv ℝ (system x j k)) := (smooth x j k).continuous_fderiv (by decide)
  have hd : ContinuousAt D 0 := by
    unfold D
    fun_prop
  exact hd.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds start)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem partialDeriv (g : E × Quad → Quad) (e : E) (z : Quad)
    (hg : ContDiff ℝ 1 g) :
    fderiv ℝ (fun y => g (e,y)) z =
      fderiv ℝ g (e,z) ∘L ContinuousLinearMap.inr ℝ E Quad := by
  have lin : HasFDerivAt (fun y : Quad => (e,y)) (ContinuousLinearMap.inr ℝ E Quad) z :=
    (hasFDerivAt_const e z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z)
  exact (HasFDerivAt.comp z (hg.differentiable (by decide) (e,z)).hasFDerivAt lin).fderiv

theorem shift {g : E × Quad → Quad} {e : E} {z : Quad}
    {x j k t : ℝ} (reg : regular x j k t z) (sm : ContDiff ℝ 1 g)
    (same : ∀ w, g (e,w) = system x j k (t,w)) (sol : system x j k (t,z) = 0) :
    ∃ f : E → Quad, f e = z ∧ ContinuousAt f e ∧ ∀ᶠ y in 𝓝 e, g (y,f y) = 0 := by
  have inv : (fderiv ℝ g (e,z) ∘L ContinuousLinearMap.inr ℝ E Quad).IsInvertible := by
    rw [← partialDeriv g e z sm, funext same, partialDeriv _ t z (smooth x j k)]
    exact reg
  have pn : (1 : WithTop ENat) ≠ 0 := by decide
  have hg := sm.contDiffAt (x := (e,z))
  exact ⟨hg.implicitFunction pn inv, hg.implicitFunction_apply_self pn inv,
    (hg.contDiffAt_implicitFunction pn inv).continuousAt,
    (hg.eventually_apply_implicitFunction pn inv).mono fun _ h => h.trans ((same z).trans sol)⟩

end
end Banks

namespace Banks
open FreeLines Filter
open scoped Topology
noncomputable section

variable {n : ℕ}
def defect (t : ℝ) (z : Quad) (c : Point61) :=
  gap (P t z.1 z.2.2.1) (V t z.2.1 z.2.2.2) c

def move (t : ℝ) (a b d e : Fin n) (w : (Fin n → Point61) × Quad) : Quad :=
  let D := fun i => defect t w.2 (w.1 i)
  (D a/t^4,(D b-D a)/t^5,D d/t^4,D e/t^2)

variable {t x j k : ℝ} {a b d e : Fin n} {c : Fin n → Point61}

theorem original (ht : 0 < t)
    (ha : c a = C t x) (hb : c b = C t (x+1)) (hd : c d = N t j) (he : c e = F t k)
    (z : Quad) : move t a b d e (c,z) = system x j k (t,z) := by
  obtain ⟨A,B,u,v⟩ := z
  simp only [move, defect,ha,hb,hd,he,central_eq,near_eq,far_eq,system]
  have h := slope_eq t A B u v x
  ext <;> field_simp
  linarith

theorem contact_iff (_ht : 0 < t) (z : Quad) :
    tangent61 (c a) (live t z) ↔ defect t z (c a) = 0 :=
  tangent (nz _ _ _)

theorem contD {f : (Fin n → Point61) → Quad} (hf : ContinuousAt f c) (i : Fin n) :
    ContinuousAt (fun w => defect t (f w) (w i)) c := by
  let g := fun w : Fin n → Point61 => (f w,w i)
  have cg : ContinuousAt g c := hf.prodMk (continuous_apply i).continuousAt
  have cc : Continuous (fun p : Quad × Point61 => defect t p.1 p.2) := by
    unfold defect gap FreeLines.sq dot P V
    fun_prop
  exact ContinuousAt.comp (f:=g) (g:=fun p => defect t p.1 p.2) cc.continuousAt cg

theorem moves {z : Quad} (ht : 0 < t) (reg : regular x j k t z)
    (sol : system x j k (t,z) = 0)
    (ha : c a = C t x) (hb : c b = C t (x+1)) (hd : c d = N t j) (he : c e = F t k) :
    ∀ᶠ w in 𝓝 c, ∃ L, line61 L ∧ tangent61 (w a) L ∧ tangent61 (w b) L ∧
      tangent61 (w d) L ∧ tangent61 (w e) L ∧
      ∀ i, Disjoint (live t z) (ball61 (c i)) → Disjoint L (ball61 (w i)) := by
  have sm : ContDiff ℝ 1 (move t a b d e) := by
    unfold move defect gap FreeLines.sq dot P V
    fun_prop
  obtain ⟨f,zero,cont,ev⟩ := shift reg sm (original ht ha hb hd he) sol
  have allClear : ∀ᶠ w in 𝓝 c, ∀ i, Disjoint (live t z) (ball61 (c i)) →
      Disjoint (live t (f w)) (ball61 (w i)) := by
    apply eventually_all.mpr
    intro i
    by_cases h : Disjoint (live t z) (ball61 (c i))
    · have pos : 0 < defect t (f c) (c i) := by
        rw [zero]
        exact (clear (nz _ _ _)).mp h
      have cg := contD (t:=t) cont i
      exact (cg.eventually (lt_mem_nhds pos)).mono fun _ hw _ => (clear (nz _ _ _)).mpr hw
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [ev,allClear] with w eq h
  simp only [move, Prod.mk_eq_zero, div_eq_zero_iff, pow_ne_zero 4 ht.ne',
    pow_ne_zero 5 ht.ne',pow_ne_zero 2 ht.ne',or_false] at eq
  obtain ⟨one,two,three,four⟩ := eq
  rw [one,sub_zero] at two
  exact ⟨live t (f w), ⟨_,_,nz _ _ _,rfl⟩, (contact_iff ht _).mpr one,
    (contact_iff ht _).mpr two,(contact_iff ht _).mpr three,(contact_iff ht _).mpr four,h⟩

end
end Banks
