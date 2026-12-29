import Layers
import Split

/-! Layer sizes and the arithmetic of the unit-weight product. -/

namespace P285
open Finset

variable {V : Type} {d w i a b c : ℕ} {m x : ℕ → ℕ}

noncomputable def layerSize (f : V → ℕ) (j : ℕ) := {z | f z = j}.ncard

/-- One-based positive sizes with a singleton initial layer. -/
def ValidProfile (d w : ℕ) (m : ℕ → ℕ) : Prop :=
  m 1 = 1 ∧ (∀ j, 1 ≤ j → j ≤ d+1 → 1 ≤ m j) ∧
    ∑ j ∈ Icc 1 (d+1), m j = d+1+w

theorem layerSize_sum [Finite V] {f : V → ℕ} (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1) :
    ∑ j ∈ Icc 1 (d+1), layerSize f j = Nat.card V := by
  let := Fintype.ofFinite V
  have h : Set.MapsTo f (↑(univ : Finset V)) (↑(Icc 1 (d+1))) :=
    fun z _ ↦ mem_Icc.mpr (hr z)
  rw [Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro j _
  have he : {z | f z = j} = (↑(univ.filter fun z ↦ f z = j) : Set V) := by ext; simp
  rw [layerSize, he, Set.ncard_coe_finset]

theorem validProfile_of_labels {f : Fin (d+1+w) → ℕ}
    (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1) (h1 : {z | f z = 1}.ncard = 1)
    (hn : ∀ j, 1 ≤ j → j ≤ d+1 → ∃ z, f z = j) :
    ValidProfile d w (layerSize f) := by
  refine ⟨h1, fun j hj hu ↦ ?_, (layerSize_sum hr).trans (Nat.card_fin _)⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr (hn j hj hu)

theorem ValidProfile.excess_sum (hm : ValidProfile d w m) :
    ∑ j ∈ Icc 1 (d+1), (m j - 1) = w := by
  have he : ∑ j ∈ Icc 1 (d+1), (m j - 1 + 1) = d+1+w := by
    rw [← hm.2.2]
    exact sum_congr rfl fun j hj ↦ Nat.sub_add_cancel
      (hm.2.1 _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
  rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at he
  omega

/-- RHS of the unit-weight specialization of (2), with both endpoint factors explicit. -/
def fullProd (d : ℕ) (m : ℕ → ℕ) : ℕ :=
  m 2 ^ (m 1 - 1) * (∏ j ∈ Icc 2 d, m j * (m (j-1) + m (j+1))^(m j-1)) *
    m d ^ (m (d+1)-1)

def excessProd (d : ℕ) (x : ℕ → ℕ) : ℕ :=
  ∏ j ∈ Icc 1 (d+1), (1+x j)*(2+x (j-1)+x (j+1))^x j

theorem fullProd_eq_excessProd (hm : ValidProfile d w m) (hl : m (d+1) = 1) :
    fullProd d m = excessProd d (fun j ↦ m j - 1) := by
  unfold fullProd excessProd
  simp only [hm.1, hl, Nat.sub_self, pow_zero, one_mul, mul_one]
  refine Eq.trans ?_ (prod_subset (s₁ := Icc 2 d) (by
    intro j hj; simp only [mem_Icc] at *; omega) ?_)
  · apply prod_congr rfl
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    have := hm.2.1 j (by omega) (by omega)
    have := hm.2.1 (j-1) (by omega) (by omega)
    have := hm.2.1 (j+1) (by omega) (by omega)
    rw [show 1 + (m j - 1) = m j by omega,
      show 2 + (m (j-1) - 1) + (m (j+1) - 1) = m (j-1) + m (j+1) by omega]
  · intro j hj hj'
    simp only [mem_Icc] at hj hj'
    have h : m j = 1 := by
      rcases (show j = 1 ∨ j = d+1 by omega) with rfl | rfl
      · exact hm.1
      · exact hl
    simp [h]

def appendLayer (d : ℕ) (m : ℕ → ℕ) (j : ℕ) := if j = d+2 then 1 else m j

theorem appendLayer_last : appendLayer d m (d+1+1) = 1 := if_pos rfl

theorem appendLayer_old {j : ℕ} (hj : j ≤ d+1) : appendLayer d m j = m j :=
  if_neg (by omega)

theorem ValidProfile.append (hm : ValidProfile d w m) :
    ValidProfile (d+1) w (appendLayer d m) := by
  refine ⟨(appendLayer_old (by omega)).trans hm.1, ?_, ?_⟩
  · intro j hj hu
    by_cases h : j = d+1+1
    · rw [h, appendLayer_last]
    · rw [appendLayer_old (by omega)]
      exact hm.2.1 j hj (by omega)
  · rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ d+1+1),
      sum_insert (by simp), appendLayer_last,
      sum_congr (s₂ := Icc 1 (d+1)) (g := m) rfl
        (fun j hj ↦ appendLayer_old (mem_Icc.mp hj).2), hm.2.2]
    omega

theorem fullProd_append (hd : 1 ≤ d) :
    fullProd (d+1) (appendLayer d m) =
      m 2 ^ (m 1 - 1) * (∏ j ∈ Icc 2 d, m j * (m (j-1) + m (j+1))^(m j-1)) *
        (m (d+1) * (m d + 1) ^ (m (d+1)-1)) := by
  unfold fullProd
  rw [appendLayer_last, Nat.sub_self, pow_zero, mul_one, appendLayer_old (by omega : 2 ≤ d+1),
    appendLayer_old (by omega : 1 ≤ d+1), ← insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ d+1),
    prod_insert (by simp), Nat.add_sub_cancel, appendLayer_last,
    appendLayer_old (by omega : d ≤ d+1), appendLayer_old (by omega : d+1 ≤ d+1),
    mul_comm (m (d+1) * _), ← mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  obtain ⟨_, hj'⟩ := mem_Icc.mp hj
  rw [appendLayer_old (by omega : j ≤ d+1), appendLayer_old (by omega : j-1 ≤ d+1),
    appendLayer_old (by omega : j+1 ≤ d+1)]

theorem fullProd_append_ge (hd : 1 ≤ d) (hl : 2 ≤ m (d+1)) :
    2 * fullProd d m ≤ fullProd (d+1) (appendLayer d m) := by
  rw [fullProd_append hd, fullProd, mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _))

theorem fullProd_append_identity (hd : 1 ≤ d) :
    fullProd (d+1) (appendLayer d m) * m d ^ (m (d+1) - 1) =
      fullProd d m * (m (d+1) * (m d + 1) ^ (m (d+1) - 1)) := by
  rw [fullProd_append hd, fullProd, mul_right_comm]

/-- The excess is supported in a three-position window; zero wings are allowed. -/
def InThree (d i : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ j ∈ Icc 1 (d+1), j ≠ i-1 → j ≠ i → j ≠ i+1 → x j = 0

private theorem window_subset (hi : 2 ≤ i) (hj : i ≤ d) :
    ({i-1, i, i+1} : Finset ℕ) ⊆ Icc 1 (d+1) := by
  intro j h
  simp only [mem_insert, mem_singleton, mem_Icc] at h ⊢
  omega

theorem sum_three (hi : 2 ≤ i) (hj : i ≤ d) (h : InThree d i x) :
    ∑ j ∈ Icc 1 (d+1), x j = x (i-1) + x (i+1) + x i := by
  rw [← sum_subset (window_subset hi hj) (f := x) (by
    intro j hj' hn
    simp only [mem_insert, mem_singleton] at hn
    exact h j hj' (by omega) (by omega) (by omega)),
    sum_insert (by simp; omega), sum_insert (by simp), sum_singleton]
  omega

theorem excessProd_three (hi : 3 ≤ i) (hj : i < d) (h : InThree d i x) :
    excessProd d x =
      (x (i-1) + 1) * (x (i+1) + 1) * (x i + 1) *
        ((x i + 2)^(x (i-1) + x (i+1)) * (x (i-1) + x (i+1) + 2)^x i) := by
  have hl := h (i-1-1) (mem_Icc.mpr (by omega)) (by omega) (by omega) (by omega)
  have hr := h (i+1+1) (mem_Icc.mpr (by omega)) (by omega) (by omega) (by omega)
  unfold excessProd
  refine Eq.trans (prod_subset (window_subset (by omega : 2 ≤ i) hj.le) ?_).symm ?_
  · intro j hj' hn
    simp only [mem_insert, mem_singleton] at hn
    simp [h j hj' (by omega) (by omega) (by omega)]
  · rw [prod_insert (by simp; omega), prod_insert (by simp), prod_singleton, hl, hr,
      Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.add_sub_cancel, pow_add]
    ring

theorem fullProd_three (hm : ValidProfile d w m) (hl : m (d+1) = 1)
    (hi : 3 ≤ i) (hj : i < d) (h : InThree d i (fun j ↦ m j - 1))
    (ha : m (i-1) = a+1) (hb : m i = b+1) (hc : m (i+1) = c+1) :
    fullProd d m = (a + 1) * (c + 1) * (b + 1) * ((b + 2)^(a+c) * (a+c+2)^b) := by
  rw [fullProd_eq_excessProd hm hl, excessProd_three hi hj h]
  simp [ha, hb, hc]

theorem fullProd_three_lt (hm : ValidProfile d w m) (hl : m (d+1) = 1)
    (hw : 64 ≤ w) (hi : 3 ≤ i) (hj : i < d) (h : InThree d i (fun j ↦ m j - 1))
    (hne : m (i-1) - 1 + (m (i+1) - 1) ≠ X w) :
    fullProd d m < second w := by
  have hs := (sum_three (by omega) hj.le h).symm.trans hm.excess_sum
  have hxy : X w + Y w = w := by unfold X Y; omega
  have hu : u w + v w = X w := by unfold u v; omega
  have hv : u w ≤ v w := by unfold u v; omega
  have hv' : v w ≤ u w + 1 := by unfold u v; omega
  have hgap := split_three_lt (hs.trans hxy.symm) (by unfold Y; omega)
    (by unfold X Y; omega) (by unfold X Y; omega) hu hv hv' hne
  rw [fullProd_eq_excessProd hm hl, excessProd_three hi hj h]
  refine hgap.trans_eq ?_
  unfold splitS second D
  ac_rfl

theorem fullProd_lt_of_last (hm : ValidProfile d w m) (hd : 1 ≤ d) (hl : 2 ≤ m (d+1))
    (hgap : first w < 2 * second w)
    (hmax : ∀ m', ValidProfile (d+1) w m' → m' (d+1+1) = 1 →
      fullProd (d+1) m' ≤ first w) :
    fullProd d m < second w :=
  Nat.lt_of_mul_lt_mul_left ((fullProd_append_ge hd hl).trans_lt
    ((hmax _ hm.append appendLayer_last).trans_lt hgap))

theorem fullProd_template (hm : ValidProfile d w m) (hw : 64 ≤ w) (hi : 3 ≤ i) (hj : i < d)
    (runner : Bool) (hs : ∀ j, 1 ≤ j → j ≤ d+1 → m j = sizes w i j runner) :
    fullProd d m = if runner then second w else first w := by
  have hl : m (d+1) = 1 := by
    rw [hs _ (by omega) le_rfl]
    unfold sizes
    split_ifs <;> omega
  have ht : InThree d i (fun j ↦ m j - 1) := by
    intro j hj' ha hb hc
    change m j - 1 = 0
    rw [hs j (mem_Icc.mp hj').1 (mem_Icc.mp hj').2]
    unfold sizes
    split_ifs <;> omega
  have ha : m (i-1) = (if runner then u w - 1 else u w) + 1 := by
    have hu : 1 ≤ u w := by unfold u X; omega
    rw [hs _ (by omega) (by omega)]
    unfold sizes
    split_ifs <;> omega
  have hb : m i = Y w + 1 := by
    rw [hs _ (by omega) (by omega)]
    unfold sizes
    split_ifs <;> omega
  have hc : m (i+1) = (if runner then v w + 1 else v w) + 1 := by
    rw [hs _ (by omega) (by omega)]
    unfold sizes
    split_ifs <;> omega
  rw [fullProd_three hm hl hi hj ht ha hb hc]
  have hsum : u w + v w = X w := by unfold u v; omega
  have hu : 1 ≤ u w := by unfold u X; omega
  cases runner
  · simp only [Bool.false_eq_true, if_false, hsum, first, D]
    ac_rfl
  · simp only [if_true, Nat.sub_add_cancel hu, show u w - 1 + (v w + 1) = X w by omega,
      second, D]
    ac_rfl

theorem fullProd_template_labels {f : Fin (d+1+w) → ℕ}
    (hw : 64 ≤ w) (hi : 3 ≤ i) (hj : i < d) (runner : Bool)
    (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1)
    (hs : ∀ j, 1 ≤ j → j ≤ d+1 → {z | f z = j}.ncard = sizes w i j runner) :
    fullProd d (layerSize f) = if runner then second w else first w := by
  refine fullProd_template ?_ hw hi hj runner hs
  refine ⟨?_, ?_, (layerSize_sum hr).trans (Nat.card_fin _)⟩
  · unfold layerSize
    rw [hs 1 le_rfl (by omega)]
    unfold sizes
    split_ifs <;> omega
  · intro j h1 hu
    unfold layerSize
    rw [hs j h1 hu]
    unfold sizes u X
    split_ifs <;> omega

end P285
