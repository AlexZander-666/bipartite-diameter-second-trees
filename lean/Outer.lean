import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace P285
/-- The maximisation in §4.4 in a denominator-free form. -/
theorem outer_peak {A B c t : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (ha : A ≤ B*c) :
    A*t ≤ B*Real.exp (c*t-1) := by
  calc
    _ ≤ B*c*t := mul_le_mul_of_nonneg_right ha ht
    _ = B*(c*t-1+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hB

/-- Strict numerical comparison after the two choices of tangent. -/
theorem outer_constants :
    (8:ℝ)/3 * Real.exp (-1) < 99/100 ∧
    (32:ℝ)/21 * Real.exp (-(15/34)) < 99/100 := by
  constructor
  · rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    have he := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith
  · rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    have he := Real.sum_le_exp_of_nonneg (x := 15/34) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at he
    linarith

/-- Inequality (13) implies the strict bound for all positive integral k. -/
theorem outer13 {F k N t : ℝ} (ht : 0 ≤ t) (hn : 34 ≤ N)
    (hk : 1 ≤ k) (hint : ∃ n : ℕ, k = n) (hkt : k/N ≤ t)
    (hF : F ≤ 4*(k+1)*t*(1-t)*Real.exp (-2*k*t+k/N)) :
    F < 99/100 := by
  have hk0 : 0 < k := by linarith
  have hn0 : 0 < N := by linarith
  by_cases h3 : 3 ≤ k
  · have hpeak := outer_peak (A := 4*(k+1)) (B := 8/3) (c := 2*k)
      ht (by norm_num) (by linarith)
    have htan : 1-t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
    calc
      F ≤ _ := hF
      _ ≤ 4*(k+1)*t*Real.exp (-t)*Real.exp (-2*k*t+k/N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htan (by positivity))
          (Real.exp_pos _).le
      _ ≤ 8/3*Real.exp (2*k*t-1)*Real.exp (-t)*Real.exp (-2*k*t+k/N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpeak (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ ≤ 8/3*Real.exp (-1) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hkt]))
          (by norm_num)
      _ < _ := outer_constants.1
  · have h2 : k ≤ 2 := by
      obtain ⟨n,rfl⟩ := hint
      have hn3 : (n:ℝ) < 3 := lt_of_not_ge h3
      have hn' : n < 3 := by exact_mod_cast hn3
      exact_mod_cast (show n ≤ 2 from Nat.le_of_lt_succ hn')
    have h2N : k/N ≤ 2/34 := (div_le_iff₀ hn0).2 (by linarith)
    have hpeak := outer_peak (A := 4*(k+1)*(2/3)) (B := 32/21) (c := 2*k+3/2)
      ht (by norm_num) (by linarith)
    have htan : 1-t ≤ 2/3 * Real.exp (1/2-3*t/2) := by
      linarith only [Real.add_one_le_exp (1/2-3*t/2)]
    calc
      F ≤ _ := hF
      _ ≤ 4*(k+1)*t*(2/3*Real.exp (1/2-3*t/2))*Real.exp (-2*k*t+k/N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htan (by positivity))
          (Real.exp_pos _).le
      _ = 4*(k+1)*(2/3)*t*Real.exp (1/2-3*t/2)*Real.exp (-2*k*t+k/N) := by ring
      _ ≤ 32/21*Real.exp ((2*k+3/2)*t-1)*Real.exp (1/2-3*t/2)*Real.exp (-2*k*t+k/N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpeak (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ ≤ 32/21*Real.exp (-(15/34)) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h2N]))
          (by norm_num)
      _ < _ := outer_constants.2

end P285
