import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card

abbrev Point61 := ℝ × ℝ × ℝ

def ball61 (c : Point61) : Set Point61 :=
  {p | (p.1-c.1)^2 + (p.2.1-c.2.1)^2 + (p.2.2-c.2.2)^2 ≤ 1}

def line61 (L : Set Point61) : Prop :=
  ∃ p v : Point61, v ≠ 0 ∧ L = Set.range (fun t : ℝ => p + t • v)

def tangent61 (c : Point61) (L : Set Point61) : Prop :=
  ∃! p, p ∈ L ∧ p ∈ ball61 c

def general61 {n : ℕ} (c : Fin n → Point61) : Prop :=
  Function.Injective c ∧
  (∀ I : Finset (Fin n), I.card = 4 →
    {L | line61 L ∧ ∀ i ∈ I, tangent61 (c i) L}.Finite) ∧
  ∀ L, line61 L → ∀ I : Finset (Fin n), I.card = 5 →
    ¬ ∀ i ∈ I, tangent61 (c i) L

def free61 {n : ℕ} (c : Fin n → Point61) : Set (Set Point61) :=
  {L | line61 L ∧ ∃ I : Finset (Fin n), I.card = 4 ∧
    (∀ i ∈ I, tangent61 (c i) L) ∧
    ∀ i, i ∉ I → Disjoint L (ball61 (c i))}

def wishpool_target_prop : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ c : Fin n → Point61, general61 c ∧
      b * (n : ℝ)^3 ≤ ((free61 c).ncard : ℝ)