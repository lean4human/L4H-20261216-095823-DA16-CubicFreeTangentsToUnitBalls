import Target
import BanksCounting

open Banks

theorem Banks.target_of_banks (build : ∀ {n m q : ℕ}, 0 < m → 0 < q →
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

theorem wishpool_solution : wishpool_target_prop := by
  apply target_of_banks
  intro n m q _ _ e
  exact assemble e
