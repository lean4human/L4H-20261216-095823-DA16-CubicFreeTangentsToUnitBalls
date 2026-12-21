import BanksGeometry

namespace Banks

open Polynomial

variable {K : Type} [Field K] [CharZero K]

private theorem cylinder_alg (S : Set K) (x y z a b u v : K)
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hu : u ∈ S) (hv : v ∈ S) (hu' : 1 + u ^ 2 ≠ 0)
    (h : (x^2 + (y-a)^2 + (z-b)^2 - 1)*(1+u^2+v^2) =
      (x+u*(y-a)+v*(z-b))^2) :
    IsAlgebraic (Algebra.adjoin ℚ S) z := by
  let R := Algebra.adjoin ℚ S
  let X₀ : R := ⟨x, Algebra.subset_adjoin hx⟩
  let Y : R := ⟨y, Algebra.subset_adjoin hy⟩
  let A : R := ⟨a, Algebra.subset_adjoin ha⟩
  let B : R := ⟨b, Algebra.subset_adjoin hb⟩
  let U : R := ⟨u, Algebra.subset_adjoin hu⟩
  let V : R := ⟨v, Algebra.subset_adjoin hv⟩
  let l : R := 1 + U ^ 2
  let w : R := B * (1 + U ^ 2) + V * (X₀ + U * (Y - A))
  let m : R := -(w + w)
  let n : R := (X₀^2 + (Y-A)^2 + B^2 - 1)*(1+U^2+V^2) -
    (X₀+U*(Y-A)-V*B)^2
  refine ⟨Polynomial.C l * X^2 + Polynomial.C m * X + Polynomial.C n, ?_, ?_⟩
  · intro he
    have hl := congrArg (fun p : R[X] => p.coeff 2) he
    simp [coeff_C_mul, coeff_X_pow] at hl
    exact hu' (congrArg (fun t : R => (t : K)) hl)
  · simp [l, m, w, n, X₀, Y, A, B, U, V, R]
    convert sub_eq_zero.mpr h using 1
    ring

theorem indep_encard_le {I S : Set K} (hi : AlgebraicIndepOn ℚ id I)
    (hs : ∀ t ∈ I, IsAlgebraic (Algebra.adjoin ℚ S) t) :
    I.encard ≤ S.encard := by
  let M := AlgebraicIndependent.matroid ℚ K
  have hI : M.Indep I := AlgebraicIndependent.matroid_indep_iff.mpr hi
  have hsub : I ⊆ M.closure S := by
    rw [show M = AlgebraicIndependent.matroid ℚ K from rfl,
      AlgebraicIndependent.matroid_closure_eq]
    intro t ht
    exact hs t ht
  have hle := hI.encard_le_eRk_of_subset hsub
  rw [M.eRk_closure_eq] at hle
  exact hle.trans (M.eRk_le_encard S)

theorem cylinder_bound {m : ℕ} (x y z : Fin m → K) (a b u v : K)
    (hu : 1 + u^2 ≠ 0)
    (h : ∀ i, (x i ^2+(y i-a)^2+(z i-b)^2-1)*(1+u^2+v^2) =
      (x i+u*(y i-a)+v*(z i-b))^2)
    {I : Set K} (hi : AlgebraicIndepOn ℚ id I)
    (hs : I ⊆ Set.range x ∪ Set.range y ∪ Set.range z ∪ {a,b,u,v}) :
    I.encard ≤ (2 * m + 4 : ℕ) := by
  let S := Set.range x ∪ Set.range y ∪ ({a,b,u,v} : Set K)
  have hr (f : Fin m → K) : (Set.range f).encard ≤ m := by
    simpa using Set.encard_image_le f Set.univ
  have hc : ({a,b,u,v} : Set K).encard ≤ 4 := by
    calc
      _ ≤ (({v} : Set K).encard + 1) + 1 + 1 := by
        exact (Set.encard_insert_le _ _).trans
          (add_le_add_left ((Set.encard_insert_le _ _).trans
            (add_le_add_left (Set.encard_insert_le _ _) _)) _)
      _ = 4 := by simp; norm_num
  refine (indep_encard_le (S := S) hi ?_).trans ?_
  · intro t ht
    by_cases hmem : t ∈ S
    · exact isAlgebraic_algebraMap (⟨t, Algebra.subset_adjoin hmem⟩ : Algebra.adjoin ℚ S)
    have htz : t ∈ Set.range z := by
      rcases hs ht with ((hxy | hz) | hparams)
      · exact (hmem (.inl hxy)).elim
      · exact hz
      · exact (hmem (.inr hparams)).elim
    obtain ⟨i, rfl⟩ := htz
    exact cylinder_alg S (x i) (y i) (z i) a b u v
      (.inl (.inl ⟨i,rfl⟩)) (.inl (.inr ⟨i,rfl⟩))
      (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S]) hu (h i)
  · calc
      S.encard ≤ ((m : ℕ) : ENat) + m + 4 :=
        (Set.encard_union_le _ _).trans (add_le_add
          ((Set.encard_union_le _ _).trans (add_le_add (hr x) (hr y))) hc)
      _ = _ := by simp [two_mul]

end Banks

noncomputable section
namespace Banks
open Filter Polynomial

variable {ι : Type}

scoped instance germRealAlgebra (U : Ultrafilter ι) :
    Algebra ℝ (Germ (U : Filter ι) ℝ) :=
  RingHom.toAlgebra ((Germ.coeRingHom (U : Filter ι)).comp (Pi.constRingHom ι ℝ))

private theorem eval_germ (U : Ultrafilter ι) (f : ι → ℝ) (p : ℝ[X]) :
    aeval (f : Germ (U : Filter ι) ℝ) p =
      ((fun i => p.eval (f i)) : Germ (U : Filter ι) ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [eval_add]
    rfl
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rfl

private theorem germ_trans (U : Ultrafilter ι) (f : ι → ℝ)
    (h : Tendsto f (U : Filter ι) cofinite) :
    Transcendental ℝ (f : Germ (U : Filter ι) ℝ) := by
  rintro ⟨p, hp, he⟩
  rw [eval_germ] at he
  have hz : ∀ᶠ i in (U : Filter ι), p.eval (f i) = 0 := Germ.coe_eq.mp he
  have hn : ∀ᶠ i in (U : Filter ι), f i ∉ (p.roots.toFinset : Set ℝ) :=
    h (Set.Finite.compl_mem_cofinite (Finset.finite_toSet _))
  obtain ⟨i, hi, hi'⟩ := (hz.and hn).exists
  exact hi' (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hi))

private theorem extend_indep {K : Type} [Field K] [CharZero K] [Algebra ℝ K]
    {S : Set ℝ} (hS : AlgebraicIndepOn ℚ id S) {t : K} (ht : Transcendental ℝ t) :
    AlgebraicIndepOn ℚ id (insert t (algebraMap ℝ K '' S)) ∧
      (insert t (algebraMap ℝ K '' S)).encard = S.encard + 1 := by
  let e := IsScalarTower.toAlgHom ℚ ℝ K
  have he : Function.Injective e := e.injective
  have hi : AlgebraicIndepOn ℚ id (e '' S) :=
    (algebraicIndependent_image he.injOn).mp ((AlgHom.algebraicIndependent_iff e he).mpr hS)
  have hn : t ∉ e '' S := by
    rintro ⟨x, _, rfl⟩
    exact ht (isAlgebraic_algebraMap x)
  refine ⟨hi.insert ?_, ?_⟩
  · change Transcendental (Algebra.adjoin ℚ (id '' (e '' S))) t
    rw [Set.image_id]
    have hl : Algebra.adjoin ℚ (e '' S) ≤ e.range :=
      Algebra.adjoin_le (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩)
    apply Transcendental.of_tower_top_of_subalgebra_le hl
    let g := (AlgEquiv.ofInjective e he).symm
    apply Transcendental.of_ringHom_of_comp_eq g (RingHom.id K) ht g.injective
    ext x
    exact congrArg Subtype.val ((AlgEquiv.ofInjective e he).apply_symm_apply x)
  · change (insert t (e '' S)).encard = S.encard + 1
    rw [Set.encard_insert_of_notMem hn, he.injOn.encard_image]

theorem ultra_indep (f : ι → ℝ) (hf : (Set.range f).Infinite)
    {S : Set ℝ} (hS : AlgebraicIndepOn ℚ id S) :
    ∃ U : Ultrafilter ι,
      AlgebraicIndepOn ℚ id
        (insert (f : Germ (U : Filter ι) ℝ) (algebraMap ℝ (Germ (U : Filter ι) ℝ) '' S)) ∧
      (insert (f : Germ (U : Filter ι) ℝ)
        (algebraMap ℝ (Germ (U : Filter ι) ℝ) '' S)).encard = S.encard + 1 := by
  have : NeBot (comap f cofinite) := by
    rw [neBot_iff, ne_eq, ← empty_mem_iff_bot, mem_comap]
    rintro ⟨s, hs, he⟩
    apply hf
    apply (mem_cofinite.mp hs).subset
    rintro _ ⟨i, rfl⟩ hi
    exact he (show i ∈ f ⁻¹' s from hi)
  refine ⟨Ultrafilter.of (comap f cofinite), extend_indep hS (germ_trans _ f ?_)⟩
  exact tendsto_iff_comap.mpr (Ultrafilter.of_le _)

end Banks

namespace Banks
open Filter

private theorem cylinder_projection_finite {ι : Type} (x y z : Fin 4 → ℝ)
    (hi : AlgebraicIndepOn ℚ id (Set.range x ∪ Set.range y ∪ Set.range z))
    (hc : (Set.range x ∪ Set.range y ∪ Set.range z).encard = 12)
    (a b u v : ι → ℝ)
    (h : ∀ t i, (x i ^ 2 + (y i - a t)^2 + (z i - b t)^2 - 1) *
      (1 + u t ^ 2 + v t ^ 2) = (x i + u t * (y i - a t) + v t * (z i - b t))^2)
    (f : ι → ℝ) (hf : f ∈ ({a, b, u, v} : Set (ι → ℝ))) :
    (Set.range f).Finite := by
  by_contra hinf
  obtain ⟨U, hi', hc'⟩ := ultra_indep f hinf hi
  let K := Germ (U : Filter ι) ℝ
  let c := algebraMap ℝ K
  have hu : 1 + (u : K)^2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
  have he (i : Fin 4) :
      (c (x i)^2 + (c (y i) - (a : K))^2 + (c (z i) - (b : K))^2 - 1) *
      (1 + (u : K)^2 + (v : K)^2) =
      (c (x i) + (u : K) * (c (y i) - (a : K)) + (v : K) * (c (z i) - (b : K)))^2 := by
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun t => h t i)
  have hs : insert (f : K) (c '' (Set.range x ∪ Set.range y ∪ Set.range z)) ⊆
      Set.range (c ∘ x) ∪ Set.range (c ∘ y) ∪ Set.range (c ∘ z) ∪
      ({(a : K), (b : K), (u : K), (v : K)} : Set K) := by
    rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
    refine Set.insert_subset (Or.inr ?_) Set.subset_union_left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf ⊢
    rcases hf with rfl | rfl | rfl | rfl <;> simp
  have hle := cylinder_bound (c ∘ x) (c ∘ y) (c ∘ z)
    (a : K) (b : K) (u : K) (v : K) hu he hi' hs
  rw [hc', hc] at hle
  norm_num at hle

theorem cylinder_finite (x y z : Fin 4 → ℝ)
    (hi : AlgebraicIndepOn ℚ id (Set.range x ∪ Set.range y ∪ Set.range z))
    (hc : (Set.range x ∪ Set.range y ∪ Set.range z).encard = 12) :
    {p : ℝ × ℝ × ℝ × ℝ | ∀ i,
      (x i ^ 2 + (y i - p.1)^2 + (z i - p.2.1)^2 - 1) *
      (1 + p.2.2.1^2 + p.2.2.2^2) =
      (x i + p.2.2.1 * (y i - p.1) + p.2.2.2 * (z i - p.2.1))^2}.Finite := by
  let S := {p : ℝ × ℝ × ℝ × ℝ | ∀ i,
    (x i ^ 2 + (y i - p.1)^2 + (z i - p.2.1)^2 - 1) *
    (1 + p.2.2.1^2 + p.2.2.2^2) =
    (x i + p.2.2.1 * (y i - p.1) + p.2.2.2 * (z i - p.2.1))^2}
  let a : S → ℝ := fun p => p.val.1
  let b : S → ℝ := fun p => p.val.2.1
  let u : S → ℝ := fun p => p.val.2.2.1
  let v : S → ℝ := fun p => p.val.2.2.2
  have h := cylinder_projection_finite x y z hi hc a b u v (fun p => p.property)
  apply ((h a (by simp)).prod ((h b (by simp)).prod ((h u (by simp)).prod (h v (by simp))))).subset
  intro p hp
  exact ⟨⟨⟨p, hp⟩, rfl⟩, ⟨⟨p, hp⟩, rfl⟩, ⟨⟨p, hp⟩, rfl⟩, ⟨⟨p, hp⟩, rfl⟩⟩

end Banks

namespace Banks
noncomputable section
open FreeLines

private theorem banksReset {p v : Point61} (a : Point61 →ₗ[ℝ] ℝ) (hv : a v ≠ 0) :
    ∃ q w : Point61, a q = 0 ∧ a w = 1 ∧ ray p v = ray q w := by
  let w := (a v)⁻¹ • v
  let q := p - a p • w
  have unit : a w = 1 := by simp [w,hv]
  refine ⟨q,w, by simp [q,unit], unit, ?_⟩
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨a p + t * a v, ?_⟩
    change p - a p • w + (a p + t * a v) • w = _
    rw [add_smul, ← add_assoc, sub_add_cancel]
    simp [w,smul_smul,hv]
  · rintro ⟨t,rfl⟩
    refine ⟨(t - a p) * (a v)⁻¹, ?_⟩
    change p + ((t - a p) * (a v)⁻¹) • v = p - a p • w + t • w
    rw [mul_smul]
    change p + (t - a p) • w = _
    rw [sub_smul]
    abel

private abbrev Chart61 := ℝ × ℝ × ℝ × ℝ

private def cyl61 {m : ℕ} (x y z : Fin m → ℝ) : Set Chart61 :=
  {p | ∀ i, (x i ^ 2 + (y i - p.1)^2 + (z i - p.2.1)^2 - 1) *
    (1 + p.2.2.1^2 + p.2.2.2^2) =
    (x i + p.2.2.1 * (y i - p.1) + p.2.2.2 * (z i - p.2.1))^2}

private def chartX (p : Chart61) := ray (0,p.1,p.2.1) (1,p.2.2.1,p.2.2.2)
private def chartY (p : Chart61) := ray (p.2.1,0,p.1) (p.2.2.2,1,p.2.2.1)
private def chartZ (p : Chart61) := ray (p.1,p.2.1,0) (p.2.2.1,p.2.2.2,1)

private theorem chart_cover {m : ℕ} (x y z : Fin m → ℝ) {L : Set Point61}
    (hl : line61 L) (ht : ∀ i, tangent61 (x i,y i,z i) L) :
    L ∈ chartX '' cyl61 x y z ∪ chartY '' cyl61 y z x ∪ chartZ '' cyl61 z x y := by
  obtain ⟨p, v, hv, rfl⟩ := hl
  change ∀ i, tangent61 (x i,y i,z i) (ray p v) at ht
  change ray p v ∈ _
  by_cases hx : v.1 ≠ 0
  · obtain ⟨⟨j,a,b⟩,⟨k,u,w⟩,hj,hk,he⟩ :=
      banksReset (p := p) (v := v) (LinearMap.fst ℝ ℝ (ℝ × ℝ)) hx
    change j = 0 at hj
    change k = 1 at hk
    subst j k
    rw [he] at ht ⊢
    refine Or.inl (Or.inl ⟨(a,b,u,w), ?_, rfl⟩)
    intro i
    have h := (tangent (show (1,u,w) ≠ (0 : Point61) by simp)).mp (ht i)
    simp [gap, FreeLines.sq, dot] at h
    dsimp
    linear_combination h
  by_cases hy : v.2.1 ≠ 0
  · obtain ⟨⟨b,j,a⟩,⟨w,k,u⟩,hj,hk,he⟩ :=
      banksReset (p := p) (v := v) ((LinearMap.fst ℝ ℝ ℝ).comp
        (LinearMap.snd ℝ ℝ (ℝ × ℝ))) hy
    change j = 0 at hj
    change k = 1 at hk
    subst j k
    rw [he] at ht ⊢
    refine Or.inl (Or.inr ⟨(a,b,u,w), ?_, rfl⟩)
    intro i
    have h := (tangent (show (w,1,u) ≠ (0 : Point61) by simp)).mp (ht i)
    simp [gap, FreeLines.sq, dot] at h
    dsimp
    linear_combination h
  have hz : v.2.2 ≠ 0 := by
    intro hz
    exact hv (Prod.ext (not_ne_iff.mp hx) (Prod.ext (not_ne_iff.mp hy) hz))
  obtain ⟨⟨a,b,j⟩,⟨u,w,k⟩,hj,hk,he⟩ :=
    banksReset (p := p) (v := v) ((LinearMap.snd ℝ ℝ ℝ).comp
      (LinearMap.snd ℝ ℝ (ℝ × ℝ))) hz
  change j = 0 at hj
  change k = 1 at hk
  subst j k
  rw [he] at ht ⊢
  refine Or.inr ⟨(a,b,u,w), ?_, rfl⟩
  intro i
  have h := (tangent (show (u,w,1) ≠ (0 : Point61) by simp)).mp (ht i)
  simp [gap, FreeLines.sq, dot] at h
  dsimp
  linear_combination h

private theorem coords_indep {n m : ℕ} {c : Fin n → Point61}
    (hi : AlgebraicIndependent ℚ
      (fun p : Fin n × Fin 3 => ![(c p.1).1,(c p.1).2.1,(c p.1).2.2] p.2))
    (f : Fin m ↪ Fin n) :
    let S := Set.range (fun i => (c (f i)).1) ∪ Set.range (fun i => (c (f i)).2.1) ∪
      Set.range (fun i => (c (f i)).2.2)
    AlgebraicIndepOn ℚ id S ∧ S.encard = (m * 3 : ℕ) := by
  let F (p : Fin m × Fin 3) := ![(c (f p.1)).1,(c (f p.1)).2.1,(c (f p.1)).2.2] p.2
  have hF : AlgebraicIndependent ℚ F :=
    hi.comp (fun p : Fin m × Fin 3 => (f p.1,p.2))
      (fun _ _ he => Prod.ext (f.injective (congrArg Prod.fst he))
        (congrArg (fun t : Fin n × Fin 3 => t.2) he))
  have hR : Set.range F = Set.range (fun i => (c (f i)).1) ∪
      Set.range (fun i => (c (f i)).2.1) ∪ Set.range (fun i => (c (f i)).2.2) := by
    ext t
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      fin_cases j
      · exact .inl (.inl ⟨i,rfl⟩)
      · exact .inl (.inr ⟨i,rfl⟩)
      · exact .inr ⟨i,rfl⟩
    · rintro ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩)
      · exact ⟨(i,0),rfl⟩
      · exact ⟨(i,1),rfl⟩
      · exact ⟨(i,2),rfl⟩
  dsimp only
  rw [← hR]
  constructor
  · change AlgebraicIndependent ℚ (fun t : Set.range F => (t : ℝ))
    rw [← Set.image_univ]
    exact AlgebraicIndependent.image (f := F)
      (hF.comp (fun i : (Set.univ : Set (Fin m × Fin 3)) => i.val) Subtype.val_injective)
  · rw [hF.injective.encard_range]
    simp

private theorem no_cyl_five (x y z : Fin 5 → ℝ)
    (hi : AlgebraicIndepOn ℚ id (Set.range x ∪ Set.range y ∪ Set.range z))
    (hc : (Set.range x ∪ Set.range y ∪ Set.range z).encard = 15)
    {p : Chart61} (hp : p ∈ cyl61 x y z) : False := by
  have hp' := cylinder_bound x y z p.1 p.2.1 p.2.2.1 p.2.2.2
    (by positivity) hp hi Set.subset_union_left
  rw [hc] at hp'
  norm_num at hp'

theorem general_of_indep {n : ℕ} {c : Fin n → Point61}
    (hi : AlgebraicIndependent ℚ
      (fun p : Fin n × Fin 3 => ![(c p.1).1,(c p.1).2.1,(c p.1).2.2] p.2)) :
    general61 c := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have h : (i, (0 : Fin 3)) = (j, (0 : Fin 3)) := hi.injective (congrArg Prod.fst hij)
    exact congrArg Prod.fst h
  · intro I hI
    let f : Fin 4 ↪ Fin n := I.orderEmbOfFin hI |>.toEmbedding
    let x (i : Fin 4) := (c (f i)).1
    let y (i : Fin 4) := (c (f i)).2.1
    let z (i : Fin 4) := (c (f i)).2.2
    obtain ⟨hd,hc⟩ := coords_indep hi f
    have hb := cylinder_finite x y z hd hc
    have he : Set.range y ∪ Set.range z ∪ Set.range x =
        Set.range x ∪ Set.range y ∪ Set.range z := by ac_rfl
    have hf : Set.range z ∪ Set.range x ∪ Set.range y =
        Set.range x ∪ Set.range y ∪ Set.range z := by ac_rfl
    have hy := cylinder_finite y z x (by rw [he]; exact hd) (by rw [he]; exact hc)
    have hz := cylinder_finite z x y (by rw [hf]; exact hd) (by rw [hf]; exact hc)
    apply (((hb.image chartX).union (hy.image chartY)).union (hz.image chartZ)).subset
    rintro L ⟨hl,ht⟩
    exact chart_cover x y z hl (fun i => ht (f i) (I.orderEmbOfFin_mem hI i))
  · intro L hl I hI ht
    let f : Fin 5 ↪ Fin n := I.orderEmbOfFin hI |>.toEmbedding
    let x (i : Fin 5) := (c (f i)).1
    let y (i : Fin 5) := (c (f i)).2.1
    let z (i : Fin 5) := (c (f i)).2.2
    obtain ⟨hd,hc⟩ := coords_indep hi f
    have he : Set.range y ∪ Set.range z ∪ Set.range x =
        Set.range x ∪ Set.range y ∪ Set.range z := by ac_rfl
    have hf : Set.range z ∪ Set.range x ∪ Set.range y =
        Set.range x ∪ Set.range y ∪ Set.range z := by ac_rfl
    rcases chart_cover x y z hl (fun i => ht (f i) (I.orderEmbOfFin_mem hI i)) with
      ((⟨p,hp,_⟩ | ⟨p,hp,_⟩) | ⟨p,hp,_⟩)
    · exact no_cyl_five x y z hd hc hp
    · exact no_cyl_five y z x (by rw [he]; exact hd) (by rw [he]; exact hc) hp
    · exact no_cyl_five z x y (by rw [hf]; exact hd) (by rw [hf]; exact hc) hp

end
end Banks

namespace Banks

theorem dense_independent {ι : Type} [Finite ι] :
    Dense {x : ι → ℝ | AlgebraicIndependent ℚ x} := by
  classical
  let := Fintype.ofFinite ι
  let U (p : {p : MvPolynomial ι ℚ // p ≠ 0}) : Set (ι → ℝ) :=
    {x | MvPolynomial.eval x (p.val.map (algebraMap ℚ ℝ)) ≠ 0}
  have ho : ∀ p, IsOpen (U p) := fun p =>
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hd : ∀ p, Dense (U p) := by
    intro p
    rw [dense_iff_inter_open]
    rintro V hV ⟨x, hx⟩
    obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp hV x hx
    by_contra he
    apply p.property
    apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    rw [map_zero]
    apply MvPolynomial.funext_set s (fun i =>
      infinite_of_mem_nhds (x i) ((hs i).1.mem_nhds (hs i).2))
    intro y hy
    rw [map_zero]
    exact not_not.mp fun hn => he ⟨y, hsub hy, hn⟩
  apply (dense_iInter_of_isOpen ho hd).mono
  intro x hx
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  have h : MvPolynomial.eval x (p.map (algebraMap ℚ ℝ)) ≠ 0 :=
    Set.mem_iInter.mp hx ⟨p, hn⟩
  rw [MvPolynomial.eval_map] at h
  exact h hp

theorem dense_centers {n : ℕ} :
    Dense {c : Fin n → Point61 | AlgebraicIndependent ℚ
      (fun p : Fin n × Fin 3 => ![(c p.1).1, (c p.1).2.1, (c p.1).2.2] p.2)} := by
  let f : (Fin n × Fin 3 → ℝ) → Fin n → Point61 :=
    fun x i => (x (i, 0), x (i, 1), x (i, 2))
  have hf : Function.Surjective f := by
    intro c
    exact ⟨fun p => ![(c p.1).1, (c p.1).2.1, (c p.1).2.2] p.2, rfl⟩
  have hc : Continuous f := by unfold f; fun_prop
  apply hf.denseRange.dense_of_mapsTo hc dense_independent
  intro x hx
  have he : (fun p : Fin n × Fin 3 =>
      ![(f x p.1).1, (f x p.1).2.1, (f x p.1).2.2] p.2) = x := by
    funext ⟨i, j⟩
    fin_cases j <;> rfl
  change AlgebraicIndependent ℚ _
  rwa [he]

end Banks
