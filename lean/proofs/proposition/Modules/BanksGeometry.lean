import Mathlib
import Target

namespace FreeLines
noncomputable section

def sq (x : Point61) : ℝ := x.1^2 + x.2.1^2 + x.2.2^2
def dot (x y : Point61) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def gap (p v c : Point61) : ℝ := sq v * (sq (p-c) - 1) - dot (p-c) v ^ 2
def ray (p v : Point61) : Set Point61 := Set.range (fun t : ℝ => p + t • v)

variable {p v c : Point61}

theorem positive (hv : v ≠ 0) : 0 < sq v := by
  unfold sq
  by_contra! le
  apply hv
  ext <;> simp <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]

theorem ball_iff (hv : v ≠ 0) (t : ℝ) :
    p + t • v ∈ ball61 c ↔ (sq v*t + dot (p-c) v)^2 + gap p v c ≤ 0 := by
  change sq (p + t • v - c) ≤ 1 ↔ _
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ (positive hv), mul_zero]
  have e : sq v * (sq (p + t • v - c) - 1) =
      (sq v*t + dot (p-c) v)^2 + gap p v c := by
    simp [gap, dot, sq]
    ring
  rw [e]

theorem hits (hv : v ≠ 0) {z : ℝ} (hz : z^2 + gap p v c ≤ 0) :
    p + ((z-dot (p-c) v)/sq v) • v ∈ ball61 c := by
  rw [ball_iff hv, mul_div_cancel₀ _ (positive hv).ne', sub_add_cancel]
  exact hz

theorem clear (hv : v ≠ 0) : Disjoint (ray p v) (ball61 c) ↔ 0 < gap p v c := by
  rw [Set.disjoint_left]
  constructor
  · intro h
    by_contra! le
    exact h (Set.mem_range_self _) (hits hv (z := 0) (by simpa using le))
  · rintro pos _ ⟨t,rfl⟩ ht
    have := (ball_iff hv t).mp ht
    linarith [sq_nonneg (sq v*t + dot (p-c) v)]

theorem tangent (hv : v ≠ 0) : tangent61 c (ray p v) ↔ gap p v c = 0 := by
  constructor
  · rintro ⟨x, ⟨⟨t,rfl⟩,ht⟩, unique⟩
    have le := (ball_iff hv t).mp ht
    have neg : gap p v c ≤ 0 := by linarith [sq_nonneg (sq v*t + dot (p-c) v)]
    have zero := unique _ ⟨Set.mem_range_self _, hits hv (p:=p) (c:=c) (z:=0) (by simpa using neg)⟩
    let z := Real.sqrt (-gap p v c)
    have e : z^2 = -gap p v c := Real.sq_sqrt (neg_nonneg.mpr neg)
    have other := unique _ ⟨Set.mem_range_self _, hits hv (z:=z) (by linarith)⟩
    have h := smul_left_injective ℝ hv (add_left_cancel (other.trans zero.symm))
    have hz := (div_left_inj' (positive hv).ne').mp h
    have : z = 0 := by linarith
    linarith [congrArg (fun y : ℝ => y^2) this]
  · intro h
    refine ⟨_, ⟨Set.mem_range_self _, hits hv (p:=p) (c:=c) (z:=0) (by simp [h])⟩, ?_⟩
    rintro _ ⟨⟨t,rfl⟩,ht⟩
    have le := (ball_iff hv t).mp ht
    rw [h, add_zero] at le
    have eq := sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))
    have tt : t = (0-dot (p-c) v)/sq v := by
      rw [eq_div_iff (positive hv).ne']
      linarith
    rw [tt]

end
end FreeLines

namespace Banks
open FreeLines
noncomputable section
variable (t A B u v x j k : ℝ)

def P : Point61 := (0,t^2*u,1+t^4*A)
def V : Point61 := (1,t*v,t^3*B)
def C : Point61 := (t^2*x,0,0)
def N : Point61 := (0,2*t^2*j,2-t^4*(j^2+1/2))
def F : Point61 := (1,t*k,2-t^2/2)

def W := 1+t^2*v^2+t^6*B^2
def low (Y H r : ℝ) :=
  W t B v * (Y^2 + 2*r*H + t^4*H^2) - t^2*(v*Y+B*(r+t^4*H))^2
def central := low t B v (u+t*v*x) (A+t*B*x) 1
def near := low t B v (u-2*j) (A+j^2+1/2) (-1)
def far :=
  let Y := t*u+v-k
  let H := t^2*A+t*B+1/2
  W t B v * (Y^2 - 2*H + t^2*H^2) - t^2*(v*Y+t*B*(-1+t^2*H))^2

def slope :=
  let Y := u+t*v*x
  let H := A+t*B*x
  let d := v^2+t^4*B^2
  W t B v * (2*Y*v+t*v^2+2*B+t^4*(2*H*B+t*B^2)) -
    t^2*d*(2*(v*Y+B*(1+t^4*H))+t*d)

theorem central_eq : gap (P t A u) (V t B v) (C t x) =
    t^4 * central t A B u v x := by
  simp [P,V,C,central,low,W,gap,FreeLines.sq,dot]
  ring

theorem near_eq : gap (P t A u) (V t B v) (N t j) =
    t^4 * near t A B u v j := by
  simp [P,V,N,near,low,W,gap,FreeLines.sq,dot]
  ring

theorem far_eq : gap (P t A u) (V t B v) (F t k) =
    t^2 * far t A B u v k := by
  simp [P,V,F,far,W,gap,FreeLines.sq,dot]
  ring

theorem slope_eq : central t A B u v (x+1) - central t A B u v x =
    t * slope t A B u v x := by
  unfold central low slope W
  ring

theorem initial :
    central 0 A B u v x = u^2+2*A ∧
    slope 0 A B u v x = 2*u*v+2*B ∧
    near 0 A B u v j = (u-2*j)^2-2*A-2*j^2-1 ∧
    far 0 A B u v k = (v-k)^2-1 := by
  simp [central,low,slope,near,far,W]
  ring

end
end Banks

namespace Banks
open FreeLines
noncomputable section
variable {u v j k : ℝ}

def Root (u v j k : ℝ) : Prop := 2*(u-j)^2 = 1 ∧ (v-k)^2 = 1

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem branches (j k : ℝ) (b d : Bool) :
    Root (j + sign b * Real.sqrt 2 / 2) (k + sign d) j k := by
  have sq2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  cases b <;> cases d <;> simp [Root,sign] <;> nlinarith

theorem zeros (r : Root u v j k) (x : ℝ) :
    central 0 (-(u^2)/2) (-u*v) u v x = 0 ∧
    slope 0 (-(u^2)/2) (-u*v) u v x = 0 ∧
    near 0 (-(u^2)/2) (-u*v) u v j = 0 ∧
    far 0 (-(u^2)/2) (-u*v) u v k = 0 := by
  obtain ⟨e,f,g,h⟩ := initial (-(u^2)/2) (-u*v) u v x j k
  rw [e,f,g,h]
  obtain ⟨hu,hv⟩ := r
  constructor
  · ring
  refine ⟨by ring, ?_, ?_⟩ <;> linarith

theorem nonsingular (r : Root u v j k) {a b c d : ℝ}
    (one : 2*a + 2*u*c = 0)
    (two : 2*b + 2*v*c + 2*u*d = 0)
    (three : -2*a + 2*(u-2*j)*c = 0)
    (four : 2*(v-k)*d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hu : u-j ≠ 0 := by
    intro e
    have := r.1
    norm_num [e] at this
  have hv : v-k ≠ 0 := by
    intro e
    have := r.2
    norm_num [e] at this
  have hc := (mul_eq_zero.mp (show (u-j)*c = 0 by linarith)).resolve_left hu
  have hd := (mul_eq_zero.mp (show (v-k)*d = 0 by linarith)).resolve_left hv
  subst c d
  simp at one two
  simp [one,two]

theorem spaced {z y y' : ℝ} (small : (z-y)^2 ≤ 1) (sep : 3 ≤ |y-y'|) :
    1 < (z-y')^2 := by
  by_contra! le
  have h1 : |z-y| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have h2 : |z-y'| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  linarith [abs_sub_le y z y', abs_sub_comm y z]

theorem clearance (r : Root u v j k) {i l : ℝ}
    (hi : 3 ≤ |j-i|) (hl : 3 ≤ |k-l|) :
    0 < near 0 (-(u^2)/2) (-u*v) u v i ∧ 0 < far 0 (-(u^2)/2) (-u*v) u v l := by
  obtain ⟨_,_,g,h⟩ := initial (-(u^2)/2) (-u*v) u v 0 i l
  rw [g,h]
  have hu := spaced (z:=u) (by linarith [r.1]) hi
  have hv := spaced (z:=v) (by linarith [r.2]) hl
  constructor <;> linarith

end
end Banks

namespace Banks
open FreeLines
noncomputable section
variable {t A B u v x j k : ℝ}

theorem secondDiff (t A B u v x y : ℝ) :
    central t A B u v y = central t A B u v x +
    (y-x) * (central t A B u v (x+1) - central t A B u v x) +
    t^2 * (v^2+t^4*B^2) * (y-x) * (y-x-1) := by
  unfold central low W
  ring

theorem nz (t B v : ℝ) : V t B v ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  norm_num [V] at this

theorem contacts (ht : 0 < t) :
    (central t A B u v x = 0 ∧ slope t A B u v x = 0 ∧
      near t A B u v j = 0 ∧ far t A B u v k = 0) ↔
    (tangent61 (C t x) (ray (P t A u) (V t B v)) ∧
      tangent61 (C t (x+1)) (ray (P t A u) (V t B v)) ∧
      tangent61 (N t j) (ray (P t A u) (V t B v)) ∧
      tangent61 (F t k) (ray (P t A u) (V t B v))) := by
  have identity := slope_eq t A B u v x
  simp only [tangent (nz t B v), central_eq, near_eq, far_eq, mul_eq_zero,
    pow_ne_zero 4 ht.ne', pow_ne_zero 2 ht.ne', false_or]
  constructor
  · rintro ⟨hc,hs,hn,hf⟩
    rw [hc,hs,mul_zero,sub_zero] at identity
    exact ⟨hc,identity,hn,hf⟩
  · rintro ⟨hc,hd,hn,hf⟩
    rw [hc,hd,sub_self] at identity
    exact ⟨hc,(mul_eq_zero.mp identity.symm).resolve_left ht.ne',hn,hf⟩

theorem centralClear (ht : 0 < t) (hv : v ≠ 0)
    (hc : central t A B u v x = 0) (hs : slope t A B u v x = 0)
    {y : ℝ} (sep : y < x ∨ x + 1 < y) :
    Disjoint (ray (P t A u) (V t B v)) (ball61 (C t y)) := by
  rw [clear (nz t B v), central_eq, secondDiff t A B u v x y, slope_eq, hc, hs]
  have h : 0 < (y-x)*(y-x-1) := by
    rcases sep with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  rw [mul_zero, mul_zero, add_zero, zero_add, mul_assoc (t^2 * _)]
  positivity

theorem outerClear (ht : 0 < t) (hn : 0 < near t A B u v j)
    (hf : 0 < far t A B u v k) :
    Disjoint (ray (P t A u) (V t B v)) (ball61 (N t j)) ∧
    Disjoint (ray (P t A u) (V t B v)) (ball61 (F t k)) := by
  rw [clear (nz t B v), clear (nz t B v), near_eq, far_eq]
  exact ⟨mul_pos (by positivity) hn,mul_pos (by positivity) hf⟩

end
end Banks
