import Peak

/-! Four distinguished positions about an adjacent pair of inner layers. -/

namespace P285.Balance
open Finset
variable {d i j : ℕ}

def fourRest (d i j : ℕ) := ((side d i).erase i).erase (2*j-i)

def fourTail (d i j : ℕ) (x : ℕ → ℕ) :=
  count (fourRest d i j) x + count (fourRest d j i) x

private theorem peak_mem (hi : 2 ≤ i ∧ i ≤ d) : i ∈ side d i := by
  exact mem_side.mpr ⟨by omega, rfl⟩

private theorem other_mem (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) : 2*j-i ∈ (side d i).erase i := by
  rw [nextLayer_iff] at hij
  simp only [mem_erase, mem_side]
  omega

private theorem next_symm (hij : nextLayer i j = true) : nextLayer j i = true :=
  nextLayer_iff.mpr (nextLayer_iff.mp hij).symm

theorem four_count (x : ℕ → ℕ) (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) :
    count (side d i) x = x i + x (2*j-i) + count (fourRest d i j) x := by
  unfold count fourRest
  rw [← add_sum_erase _ x (peak_mem hi), ← add_sum_erase _ x (other_mem hi hj hij), add_assoc]

private theorem rest_sizes (x : ℕ → ℕ) (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) :
    sizes (side d i) x ≤ (1+(x i:ℝ)) * (1+x (2*j-i)) * 2^count (fourRest d i j) x := by
  unfold sizes
  rw [← mul_prod_erase _ _ (peak_mem hi), ← mul_prod_erase _ _ (other_mem hi hj hij), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sizes_pow _ _) (by positivity)

theorem four_sizes (x : ℕ → ℕ) (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) :
    sizes (side d i) x * sizes (side d j) x ≤
      (1+(x i:ℝ))*(1+x j)*(1+x (2*j-i))*(1+x (2*i-j))*2^fourTail d i j x := by
  have ha := rest_sizes x hi hj hij
  have hb := rest_sizes x hj hi (next_symm hij)
  refine (mul_le_mul ha hb (sizes_nonneg _ _) ((sizes_nonneg _ _).trans ha)).trans_eq ?_
  rw [fourTail, pow_add]
  ac_rfl

theorem four_missing (x : ℕ → ℕ) (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) :
    (x (2*j-i):ℝ)*x (2*i-j) + (min (x i) (x j):ℕ) * (fourTail d i j x:ℝ) ≤
      missing (side d i) (side d j) x x nextLayer := by
  have hji := next_symm hij
  have he := nextLayer_iff.mp hij
  let F := fun k l ↦ if nextLayer k l then 0 else (x k:ℝ)*x l
  let row := fun k ↦ ∑ l ∈ side d j, F k l
  have hf (k l) : 0 ≤ F k l := by unfold F; split <;> positivity
  have ha : (x (2*j-i):ℝ)*x (2*i-j) ≤ row (2*j-i) := by
    have hn : ¬nextLayer (2*j-i) (2*i-j) = true := by rw [nextLayer_iff]; omega
    have hs := single_le_sum (f := F (2*j-i)) (fun l _ ↦ hf _ l)
      (mem_of_mem_erase (other_mem hj hi hji))
    simpa only [F, if_neg hn] using hs
  have hb : (x i:ℝ) * (count (fourRest d j i) x:ℝ) ≤ row i := by
    rw [count, Nat.cast_sum, mul_sum]
    have ht : fourRest d j i ⊆ side d j := (erase_subset _ _).trans (erase_subset _ _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := F i) ht (fun l _ _ ↦ hf _ l))
    apply sum_le_sum
    intro l hl
    simp only [fourRest, mem_erase] at hl
    have hn : ¬nextLayer i l = true := by rw [nextLayer_iff]; omega
    simp only [F, if_neg hn, le_refl]
  have hc : (count (fourRest d i j) x:ℝ) * x j ≤ ∑ k ∈ fourRest d i j, row k := by
    rw [count, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro k hk
    simp only [fourRest, mem_erase] at hk
    have hn : ¬nextLayer k j = true := by rw [nextLayer_iff]; omega
    have hs := single_le_sum (f := F k) (fun l _ ↦ hf _ l) (peak_mem hj)
    simpa only [F, if_neg hn] using hs
  change _ ≤ ∑ k ∈ side d i, row k
  rw [← add_sum_erase _ row (peak_mem hi), ← add_sum_erase _ row (other_mem hi hj hij),
    fourTail, Nat.cast_add, mul_add]
  have hl : (↑(min (x i) (x j)) : ℝ) ≤ x i := by exact_mod_cast min_le_left _ _
  have hr : (↑(min (x i) (x j)) : ℝ) ≤ x j := by exact_mod_cast min_le_right _ _
  have hb' := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans hb
  have hc' := (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans hc
  unfold fourRest at hb' hc' ⊢
  linarith only [ha, hb', hc']

theorem four_bounds (x : ℕ → ℕ) (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) :
    x i + x (2*j-i) ≤ count (side d i) x ∧
    x j + x (2*i-j) ≤ count (side d j) x ∧
    count (side d i) x + count (side d j) x =
      x i + x j + x (2*j-i) + x (2*i-j) + fourTail d i j x ∧
    (x (2*j-i):ℝ)*x (2*i-j) + (min (x i) (x j):ℕ) * (fourTail d i j x:ℝ) ≤
      missing (side d i) (side d j) x x nextLayer ∧
    sizes (side d i) x * sizes (side d j) x ≤
      (1+(x i:ℝ))*(1+x j)*(1+x (2*j-i))*(1+x (2*i-j))*2^fourTail d i j x := by
  have ha := four_count x hi hj hij
  have hb := four_count x hj hi (next_symm hij)
  refine ⟨by omega, by omega, ?_, four_missing x hi hj hij, four_sizes x hi hj hij⟩
  unfold fourTail
  omega

private theorem off_four {x : ℕ → ℕ} (hij : nextLayer i j = true)
    (ht : fourTail d i j x = 0) {k : ℕ} (hk : k ∈ Icc 1 (d+1))
    (hi : k ≠ i) (hj : k ≠ j) (ha : k ≠ 2*j-i) (hb : k ≠ 2*i-j) :
    x k = 0 := by
  unfold fourTail count at ht
  rw [mem_Icc] at hk
  rw [nextLayer_iff] at hij
  by_cases h : k%2 = i%2
  · have hm : k ∈ fourRest d i j :=
      mem_erase.mpr ⟨ha, mem_erase.mpr ⟨hi, mem_side.mpr ⟨hk, h⟩⟩⟩
    have he := single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) hm
    omega
  · have hm : k ∈ fourRest d j i :=
      mem_erase.mpr ⟨hb, mem_erase.mpr ⟨hj, mem_side.mpr ⟨hk, by omega⟩⟩⟩
    have he := single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) hm
    omega

theorem four_three (x : ℕ → ℕ) (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) (ht : fourTail d i j x = 0)
    (hz : min (x (2*j-i)) (x (2*i-j)) = 0) :
    ∃ k, 2 ≤ k ∧ k ≤ d ∧ InThree d k x := by
  have he := nextLayer_iff.mp hij
  rcases (show x (2*j-i) = 0 ∨ x (2*i-j) = 0 by omega) with ha | hb
  · refine ⟨i, hi.1, hi.2, ?_⟩
    intro k hk h1 h2 h3
    by_cases h : k = 2*j-i
    · rwa [h]
    exact off_four hij ht hk h2 (by omega) h (by omega)
  · refine ⟨j, hj.1, hj.2, ?_⟩
    intro k hk h1 h2 h3
    by_cases h : k = 2*i-j
    · rwa [h]
    exact off_four hij ht hk (by omega) h2 (by omega) h

theorem four_three_inner (x : ℕ → ℕ) (hi : 2 ≤ i ∧ i ≤ d) (hj : 2 ≤ j ∧ j ≤ d)
    (hij : nextLayer i j = true) (ht : fourTail d i j x = 0)
    (hz : min (x (2*j-i)) (x (2*i-j)) = 0)
    (hd : 4 ≤ d) (h1 : x 1 = 0) (hl : x (d+1) = 0) :
    ∃ k, 3 ≤ k ∧ k < d ∧ InThree d k x := by
  obtain ⟨k, hk, hu, h⟩ := four_three x hi hj hij ht hz
  let l := max 3 (min k (d-1))
  have he : l = max 3 (min k (d-1)) := rfl
  refine ⟨l, by omega, by omega, ?_⟩
  intro t ht' ha hb hc
  by_cases hleft : t = 1
  · rwa [hleft]
  by_cases hright : t = d+1
  · rwa [hright]
  have := mem_Icc.mp ht'
  exact h t ht' (by omega) (by omega) (by omega)

end P285.Balance
