import Balance
import Budget
import Profile

namespace P285.Balance
open Finset
variable {d w i j : ℕ} {m x : ℕ → ℕ}

def side (d i : ℕ) := (Icc 1 (d+1)).filter (fun j => j%2 = i%2)
def nextLayer (i j : ℕ) := decide (i+1=j ∨ j+1=i)

@[simp] theorem mem_side {a : ℕ} :
    a ∈ side d i ↔ (1 ≤ a ∧ a ≤ d+1) ∧ a%2 = i%2 := by simp [side]

@[simp] theorem nextLayer_iff : nextLayer i j = true ↔ i+1=j ∨ j+1=i := by
  simp [nextLayer]

theorem nextLayer_flip : flip nextLayer = nextLayer := by
  funext i j
  simp [flip,nextLayer,or_comm]

theorem side_eq (d : ℕ) (h : i%2 = j%2) : side d i = side d j := by
  ext a
  simp [h]

theorem side_union (d : ℕ) (h : i%2 ≠ j%2) :
    side d i ∪ side d j = Icc 1 (d+1) := by
  ext a
  simp only [mem_union,mem_side,mem_Icc]
  omega

theorem side_disjoint (d : ℕ) (h : i%2 ≠ j%2) : Disjoint (side d i) (side d j) := by
  rw [disjoint_left]
  intro a ha hb
  exact h ((mem_side.mp ha).2.symm.trans (mem_side.mp hb).2)

theorem side_count (d : ℕ) (x : ℕ → ℕ) (h : i%2 ≠ j%2) :
    count (side d i) x + count (side d j) x = ∑ a ∈ Icc 1 (d+1), x a := by
  unfold count
  rw [← sum_union (side_disjoint d h), side_union d h]

theorem side_degree (d i j : ℕ) : degreeTwo (side d i) (side d j) nextLayer := by
  intro a _
  have hs : (side d j).filter (nextLayer a ·) ⊆ ({a-1,a+1} : Finset ℕ) := by
    intro b hb
    simp only [mem_filter,mem_side,nextLayer_iff] at hb
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card hs).trans (by simp)

theorem side_powers (d : ℕ) (x : ℕ → ℕ) (h1 : x 1 = 0) (hl : x (d+1) = 0)
    (h : i%2 ≠ j%2) :
    sizes (side d i) x * powers (side d i) (side d j) x x nextLayer =
      ∏ a ∈ side d i, ((1:ℝ)+x a)*(2+x (a-1)+x (a+1))^x a := by
  unfold sizes powers
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro a ha
  simp only [mem_side] at ha
  by_cases he : a = 1 ∨ a = d+1
  · rcases he with rfl|rfl
    · simp [h1]
    · simp [hl]
  have hn : (side d j).filter (nextLayer a ·) = ({a-1,a+1} : Finset ℕ) := by
    ext b
    simp only [mem_filter,mem_side,nextLayer_iff,mem_insert,mem_singleton]
    omega
  rw [hn]
  simp only [mass,count,sum_insert (by simp : a-1 ∉ ({a+1} : Finset ℕ)),
    sum_singleton,Nat.cast_add,add_assoc]

theorem side_phi (d : ℕ) (x : ℕ → ℕ) (h1 : x 1 = 0) (hl : x (d+1) = 0)
    (h : i%2 ≠ j%2) :
    phi (side d i) (side d j) x x nextLayer = (excessProd d x:ℝ) := by
  unfold phi excessProd
  rw [nextLayer_flip, ← side_union d h, prod_union (side_disjoint d h)]
  push_cast
  rw [← side_powers d x h1 hl h, ← side_powers d x h1 hl h.symm]
  ring

/-- The even and odd cases of (7), combined using r = X-Y in {0,1}. -/
theorem lower_power (hw : 64 ≤ w) :
    (1-2/(w:ℝ))*((w:ℝ)/2+2)^w ≤ ((Y w:ℝ)+2)^X w*((X w:ℝ)+2)^Y w := by
  let r := X w - Y w
  have hr1 : (r:ℝ) ≤ 1 := by exact_mod_cast (show r ≤ 1 by unfold r X Y; omega)
  have he : X w = Y w + r := by unfold r X Y; omega
  have hs : X w + Y w = w := by unfold X Y; omega
  have hs' : (X w:ℝ) + Y w = w := by exact_mod_cast hs
  have he' : (X w:ℝ) = Y w + (r:ℝ) := by exact_mod_cast he
  have hwr : (64:ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : 0 < (w:ℝ) := by linarith
  let δ := (r:ℝ)/((w:ℝ)+4)
  have hd0 : 0 ≤ δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by unfold δ; rw [div_le_iff₀ (by positivity)]; linarith
  have hwd : (w:ℝ)*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hr1 hw0.le]
  have hy : (Y w:ℝ) ≤ w := by linarith [Nat.cast_nonneg (α := ℝ) (X w)]
  have hyd : (Y w:ℝ)*δ ≤ 1 := (mul_le_mul_of_nonneg_right hy hd0).trans hwd
  have hrd : (r:ℝ)*δ ≤ 1 := by
    simpa using (mul_le_mul hr1 hd1 hd0 (by norm_num))
  have herr : (r:ℝ)*δ + Y w*δ^2 ≤ 2/(w:ℝ) := by
    have hh : (r:ℝ)*δ + Y w*δ^2 ≤ 2*δ := by
      linarith only [mul_le_mul_of_nonneg_right hr1 hd0, mul_le_mul_of_nonneg_right hyd hd0]
    exact hh.trans ((le_div_iff₀ hw0).2 (by linarith only [hwd]))
  have hA : 1-(r:ℝ)*δ ≤ (1-δ)^r := by
    simpa only [sub_eq_add_neg,mul_neg] using
      one_add_mul_le_pow (show -2 ≤ -δ by linarith) r
  have hB : 1-(Y w:ℝ)*δ^2 ≤ (1-δ^2)^Y w := by
    simpa only [sub_eq_add_neg,mul_neg] using one_add_mul_le_pow
      (show -2 ≤ -δ^2 by nlinarith) (Y w)
  have hprod : 1-2/(w:ℝ) ≤ (1-δ)^r * (1-δ^2)^Y w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hrd) |>.trans
      (mul_le_mul_of_nonneg_right hA (pow_nonneg (by nlinarith : 0 ≤ 1-δ^2) _)))
    linarith only [herr, mul_nonneg (show 0 ≤ (r:ℝ)*δ by positivity)
      (show 0 ≤ (Y w:ℝ)*δ^2 by positivity)]
  have hK : ((w:ℝ)/2+2)*δ = (r:ℝ)/2 := by unfold δ; field_simp; ring
  have h1 : (Y w:ℝ)+2 = (1-δ)*((w:ℝ)/2+2) := by linarith
  have h2 : (X w:ℝ)+2 = (1+δ)*((w:ℝ)/2+2) := by linarith
  refine (mul_le_mul_of_nonneg_right hprod (show 0 ≤ ((w:ℝ)/2+2)^w by positivity)).trans ?_
  rw [h1,h2,mul_pow,mul_pow,mul_mul_mul_comm ((1-δ)^X w),
    ← pow_add, hs, he, pow_add, show 1-δ^2 = (1-δ)*(1+δ) by ring, mul_pow]
  exact le_of_eq (by ring)

theorem lower7 (hw : 64 ≤ w) :
    (1-2/(w:ℝ))*((w:ℝ)/2)^3/4 * ((w:ℝ)/2+2)^w ≤ (second w:ℝ) := by
  have hx : (w:ℝ) ≤ 2 * X w := by exact_mod_cast (show w ≤ 2*X w by unfold X; omega)
  have hy : (w:ℝ) ≤ 2 * (Y w+1:ℝ) := by
    exact_mod_cast (show w ≤ 2*(Y w+1) by unfold Y; omega)
  have hu : (1:ℝ) ≤ u w := by exact_mod_cast (show 1 ≤ u w by unfold u X; omega)
  have huv : (u w:ℝ) + v w = X w := by exact_mod_cast (show u w + v w = X w by unfold u v; omega)
  have hq : (v w:ℝ) ≤ u w+1 := by
    exact_mod_cast (show v w ≤ u w+1 by unfold u v; omega)
  have hp : (u w:ℝ) ≤ v w := by exact_mod_cast (show u w ≤ v w by unfold u v; omega)
  have hw0 : (64:ℝ) ≤ w := by exact_mod_cast hw
  have hwp : (0:ℝ) < w := by linarith
  have hbase : ((w:ℝ)/2)^2/4 ≤ (u w:ℝ)*(v w+2) := by
    have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ w by positivity) hx 2
    have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hp) (show (v w:ℝ)-u w ≤ 1 by linarith) 2
    rw [← huv] at h1
    linarith only [h1,h2,hu]
  have hfac : ((w:ℝ)/2)^3/4 ≤ (u w:ℝ)*(v w+2)*(Y w+1) := by
    have hh := mul_le_mul hbase (show (w:ℝ)/2 ≤ Y w+1 by linarith)
      (by positivity) (by positivity)
    linarith only [hh]
  have hd : 0 < 1-2/(w:ℝ) := sub_pos.mpr ((div_lt_iff₀ hwp).2 (by linarith))
  unfold second D
  push_cast
  have h := mul_le_mul hfac (lower_power hw) (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ring

theorem balance11 {α β : Type*} (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ)
    (R : α → β → Bool) {w : ℝ} (hw : 64 ≤ w) (hs : mass s x + mass t y = w)
    (hpq : mass t y ≤ mass s x) (hd : degreeTwo s t R) (he : degreeTwo t s (flip R))
    (h7 : (1-2/w)*(w/2)^3/4 * (w/2+2)^(count s x + count t y) ≤ phi s t x y R) :
    26 ≤ mass t y ∧ missing s t x y R / (mass s x * mass t y) +
      4*((mass s x - mass t y)/w)^2 < 1/6 := by
  have h := balance10 s t x y R hw hs hpq hd he h7
  exact budget10_11 hw hs hpq h.1 ⟨count t y,rfl⟩ (missing_nonneg s t x y R) h.2

theorem pos_max {s : Finset ℕ} (h : 0 < mass s x) :
    ∃ a ∈ s, 0 < x a ∧ ∀ b ∈ s, x b ≤ x a := by
  have hn : s.Nonempty := by
    by_contra! he
    simp [he, mass, count] at h
  obtain ⟨a,ha,hmax⟩ := exists_max_image s x hn
  refine ⟨a,ha,?_,hmax⟩
  by_contra! h0
  have he : count s x = 0 := sum_eq_zero fun b hb => Nat.eq_zero_of_le_zero
    ((hmax b hb).trans h0)
  simp [mass,he] at h

theorem excess_peaks (h1 : x 1 = 0) (hl : x (d+1) = 0) (hw : 64 ≤ w)
    (hs : ∑ a ∈ Icc 1 (d+1), x a = w) (hS : second w ≤ excessProd d x) :
    ∃ i j : ℕ, 2 ≤ i ∧ i ≤ d ∧ 2 ≤ j ∧ j ≤ d ∧ (i+1=j ∨ j+1=i) ∧
      0 < x i ∧ 0 < x j ∧ (∀ a ∈ side d i, x a ≤ x i) ∧ (∀ b ∈ side d j, x b ≤ x j) ∧
      count (side d j) x ≤ count (side d i) x ∧ 26 ≤ count (side d j) x ∧
      13/18 < (1/(mass (side d j) x+2)+1/(mass (side d i) x+2))*min (x i:ℝ) (x j:ℝ) := by
  obtain ⟨a,b,hpar,hpq⟩ : ∃ a b : ℕ, a%2 ≠ b%2 ∧ count (side d b) x ≤ count (side d a) x := by
    rcases le_total (count (side d 0) x) (count (side d 1) x) with h|h
    · exact ⟨1,0,by decide,h⟩
    · exact ⟨0,1,by decide,h⟩
  let s := side d a
  let t := side d b
  have hcnt : count s x + count t x = w := (side_count d x hpar).trans hs
  have hsum : mass s x + mass t x = (w:ℝ) := by unfold mass; exact_mod_cast hcnt
  have horder : mass t x ≤ mass s x := Nat.cast_le.mpr hpq
  have hd : degreeTwo s t nextLayer := side_degree _ _ _
  have he : degreeTwo t s (flip nextLayer) := by rw [nextLayer_flip]; exact side_degree _ _ _
  have h7 : (1-2/(w:ℝ))*((w:ℝ)/2)^3/4 * ((w:ℝ)/2+2)^(count s x + count t x) ≤
      phi s t x x nextLayer := by
    rw [hcnt, side_phi d x h1 hl hpar]
    exact (lower7 hw).trans (Nat.cast_le.mpr hS)
  obtain ⟨hq26,h11⟩ := balance11 s t x x nextLayer (by exact_mod_cast hw) hsum horder hd he h7
  have hq : 0 < mass t x := by linarith
  obtain ⟨i,hi,hix,hi'⟩ := pos_max (hq.trans_le horder)
  obtain ⟨j,hj,hjx,hj'⟩ := pos_max hq
  have hu := missing_max s t x x nextLayer (Nat.cast_nonneg (x i))
    (fun c hc => Nat.cast_le.mpr (hi' c hc)) he
  have hv := missing_max t s x x (flip nextLayer) (Nat.cast_nonneg (x j))
    (fun c hc => Nat.cast_le.mpr (hj' c hc)) hd
  rw [← missing_comm s t x x nextLayer] at hv
  have ha : nextLayer i j = true :=
    budget_adjacent (hq.trans_le horder) hq h11 hu hv (missing_pair s t x x nextLayer hi hj)
  have hLoss := budget_loss hsum horder hq26 h11 hu hv
  have hi0 := mem_side.mp hi
  have hj0 := mem_side.mp hj
  have hi1 : i ≠ 1 := by rintro rfl; omega
  have hj1 : j ≠ 1 := by rintro rfl; omega
  have hi2 : i ≠ d+1 := by rintro rfl; omega
  have hj2 : j ≠ d+1 := by rintro rfl; omega
  refine ⟨i,j,by omega,by omega,by omega,by omega,nextLayer_iff.mp ha,hix,hjx,?_⟩
  rw [side_eq d hi0.2, side_eq d hj0.2]
  unfold mass at hq26
  exact ⟨hi',hj',hpq,by exact_mod_cast hq26,hLoss⟩

theorem peaks (hm : ValidProfile d w m) (hl : m (d+1) = 1) (hw : 64 ≤ w)
    (hS : second w ≤ fullProd d m) :
    let x := fun j => m j - 1
    ∃ i j : ℕ, 2 ≤ i ∧ i ≤ d ∧ 2 ≤ j ∧ j ≤ d ∧ (i+1=j ∨ j+1=i) ∧
      0 < x i ∧ 0 < x j ∧ (∀ a ∈ side d i, x a ≤ x i) ∧ (∀ b ∈ side d j, x b ≤ x j) ∧
      count (side d j) x ≤ count (side d i) x ∧ 26 ≤ count (side d j) x ∧
      13/18 < (1/(mass (side d j) x+2)+1/(mass (side d i) x+2))*min (x i:ℝ) (x j:ℝ) := by
  rw [fullProd_eq_excessProd hm hl] at hS
  exact excess_peaks (x := fun j => m j - 1) (by simp [hm.1]) (by simp [hl])
    hw hm.excess_sum hS

end P285.Balance
