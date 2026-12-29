import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace P285
namespace Balance
open Finset
variable {α β : Type*}

def count (s : Finset α) (x : α → ℕ) := ∑ i ∈ s, x i
noncomputable def mass (s : Finset α) (x : α → ℕ) : ℝ := ↑(count s x)
noncomputable def sizes (s : Finset α) (x : α → ℕ) : ℝ := ∏ i ∈ s, (1+(x i : ℝ))
noncomputable def missing (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ)
    (R : α → β → Bool) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, if R i j then 0 else (x i : ℝ)*y j
noncomputable def powers (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ)
    (R : α → β → Bool) : ℝ :=
  ∏ i ∈ s, (2+mass (t.filter (R i ·)) y) ^ x i
noncomputable def phi (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ)
    (R : α → β → Bool) : ℝ :=
  powers s t x y R * powers t s y x (flip R) * (sizes s x * sizes t y)
def degreeTwo (s : Finset α) (t : Finset β) (R : α → β → Bool) : Prop :=
  ∀ i ∈ s, (t.filter (R i ·)).card ≤ 2

variable (s : Finset α) (t : Finset β) (x : α → ℕ) (y : β → ℕ) (R : α → β → Bool)

theorem mass_nonneg : 0 ≤ mass s x := Nat.cast_nonneg _
theorem sizes_nonneg : 0 ≤ sizes s x :=
  prod_nonneg fun _ _ => by positivity
theorem missing_nonneg : 0 ≤ missing s t x y R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
theorem powers_nonneg : 0 ≤ powers s t x y R :=
  prod_nonneg fun i _ => pow_nonneg (add_nonneg (by norm_num) (mass_nonneg _ _)) _

theorem missing_comm : missing s t x y R = missing t s y x (flip R) := by
  unfold missing
  rw [sum_comm]
  simp only [flip, mul_comm]

theorem missing_sum :
    missing s t x y R =
    ∑ i ∈ s, (x i:ℝ)*(mass t y - mass (t.filter (R i ·)) y) := by
  apply sum_congr rfl
  intro i _
  simp only [mass, count, Nat.cast_sum, sum_filter, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  cases h : R i j <;> simp

/-- The tangent inequality works even when the exponent is zero. -/
theorem pow_tangent {a b : ℝ} (n : ℕ) (ha : 0 ≤ a) (hb : 0 < b) :
    a^n ≤ b^n * Real.exp (n*((a-b)/b)) := by
  rw [Real.exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ ha
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((a-b)/b)) hb.le
  rw [mul_add, mul_div_cancel₀ _ hb.ne', mul_one, sub_add_cancel] at h
  exact h

theorem half_bound :
    powers s t x y R ≤
    (mass t y+2)^count s x * Real.exp (-missing s t x y R / (mass t y+2)) := by
  have hb : 0 < mass t y + 2 := by linarith [mass_nonneg t y]
  rw [missing_sum, ← sum_neg_distrib, div_eq_mul_inv, sum_mul, Real.exp_sum,
    count, ← prod_pow_eq_pow_sum s x, ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => pow_nonneg (add_nonneg (by norm_num) (mass_nonneg _ _)) _)
  intro i _
  refine (pow_tangent (x i) (add_nonneg (by norm_num : (0:ℝ) ≤ 2) (mass_nonneg _ _)) hb).trans ?_
  apply le_of_eq
  congr 2
  ring

/-- Equation (8), with the same missing-pair sum charged in each direction. -/
theorem bound8 :
    phi s t x y R ≤
      ((mass t y+2)^count s x * (mass s x+2)^count t y) *
        Real.exp (-(1/(mass t y+2)+1/(mass s x+2))*missing s t x y R) *
        (sizes s x * sizes t y) := by
  have hx := half_bound s t x y R
  have hy := half_bound t s y x (flip R)
  rw [← missing_comm s t x y R] at hy
  unfold phi
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sizes_nonneg _ _) (sizes_nonneg _ _))
  refine (mul_le_mul hx hy (powers_nonneg _ _ _ _ _)
    ((powers_nonneg _ _ _ _ _).trans hx)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  apply le_of_eq
  congr 2
  ring

/-- Equation (9), including the case in which one colour has zero total excess. -/
theorem bound9 {p q w : ℝ} {m n : ℕ} (hp : p = m) (hq : q = n)
    (hs : p+q = w) (hw : 0 < w) :
    (q+2)^m * (p+2)^n ≤ (2+2*p*q/w)^(m+n) ∧
    (2+2*p*q/w)^(m+n) ≤ (w/2+2)^(m+n)*Real.exp (-((p-q)^2)/(w+4)) := by
  have hp0 : 0 ≤ p := hp.symm ▸ Nat.cast_nonneg m
  have hq0 : 0 ≤ q := hq.symm ▸ Nat.cast_nonneg n
  let M := 2+2*p*q/w
  have hM : 0 < M := by unfold M; positivity
  constructor
  · have h1 := pow_tangent m (show 0 ≤ q+2 by positivity) hM
    have h2 := pow_tangent n (show 0 ≤ p+2 by positivity) hM
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_add, ← hp, ← hq]
    have hz : p*((q+2-M)/M) + q*((p+2-M)/M) = 0 := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      have hh : p*(q+2-M) + q*(p+2-M) = 0 := by
        unfold M
        field_simp
        rw [← hs]
        ring
      rw [hh, zero_div]
    rw [hz, Real.exp_zero, mul_one]
  · refine (pow_tangent (m+n) hM.le (show 0 < w/2+2 by positivity)).trans ?_
    apply le_of_eq
    rw [Nat.cast_add, ← hp, ← hq, hs]
    congr 2
    unfold M
    field_simp
    rw [← hs]
    ring

theorem sizes_pow : sizes s x ≤ 2 ^ count s x := by
  unfold count
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  simpa [show (1:ℝ)+1 = 2 by norm_num] using (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) (x i))

theorem sizes_two (hs : s.card ≤ 2) : sizes s x ≤ (mass s x+2)^2 / 4 := by
  classical
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
  · rw [card_eq_zero.mp h]
    norm_num [sizes,mass,count]
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    simp only [sizes,mass,count,sum_singleton,prod_singleton]
    linarith [sq_nonneg (x a : ℝ)]
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
    simp [sizes,mass,count,hab]
    linarith [sq_nonneg ((x a : ℝ)-x b)]

/-- Choose the two largest entries via a maximum over subsets of cardinality at most two.
The empty subset also handles a colour with no entries. -/
theorem sizes_excess (hdeg : degreeTwo t s (flip R)) (hq : 0 < mass t y) :
    sizes s x ≤ (mass s x+2)^2 / 4 *
      Real.exp (Real.log 2 * (missing s t x y R / mass t y)) := by
  classical
  let L := s.powerset.filter (fun a => a.card ≤ 2)
  have hL : L.Nonempty := ⟨∅, by simp [L]⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image L (fun b => mass b x) hL
  obtain ⟨has,hc⟩ := mem_filter.mp ha
  have has' := mem_powerset.mp has
  have hadd : mass (s \ a) x + mass a x = mass s x := by
    simp only [mass, count, ← Nat.cast_add, sum_sdiff has']
  have hE : mass (s \ a) x * mass t y ≤ missing s t x y R := by
    rw [missing_comm, missing_sum]
    unfold mass
    rw [show (count t y:ℝ) = ∑ j ∈ t, (y j:ℝ) from Nat.cast_sum _ _, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hmax' : mass (s.filter (flip R j ·)) x ≤ mass a x :=
      hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), hdeg j hj⟩)
    unfold mass at hmax' hadd
    linarith only [hmax',hadd]
  have hr := (le_div_iff₀ hq).2 hE
  have hsmall : sizes (s \ a) x ≤ Real.exp (Real.log 2*(missing s t x y R / mass t y)) := by
    have ht := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    rw [mul_comm (Real.log 2) (mass _ _), mass, Real.exp_nat_mul, Real.exp_log (by norm_num)] at ht
    exact (sizes_pow _ _).trans ht
  have hbig : sizes a x ≤ (mass s x+2)^2 /4 := by
    refine (sizes_two _ _ hc).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [mass_nonneg a x]) ?_ 2) (by norm_num))
    linarith only [hadd,mass_nonneg (s \ a) x]
  have heq : sizes s x = sizes a x * sizes (s \ a) x := by
    unfold sizes
    rw [mul_comm, prod_sdiff has']
  rw [heq]
  exact mul_le_mul hbig hsmall (sizes_nonneg _ _) (by positivity)

theorem size_product {w : ℝ} (hs : mass s x + mass t y = w)
    (hp : 0 < mass s x) (hq : 0 < mass t y)
    (hd : degreeTwo s t R) (he : degreeTwo t s (flip R)) :
    sizes s x * sizes t y ≤ (w/2+2)^4 /16 *
      Real.exp (Real.log 2*(1/mass s x + 1/mass t y)*missing s t x y R) := by
  have h1 := sizes_excess s t x y R he hq
  have h2 := sizes_excess t s y x (flip R) hd hp
  rw [← missing_comm s t x y R] at h2
  refine (mul_le_mul h1 h2 (sizes_nonneg _ _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  have hh (E p q : ℝ) :
      Real.log 2*(E/q) + Real.log 2*(E/p) = Real.log 2*(1/p+1/q)*E := by ring
  rw [hh]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hA : (mass s x+2)*(mass t y+2) ≤ (w/2+2)^2 := by
    rw [← hs]
    linarith only [sq_nonneg (mass s x - mass t y)]
  linarith only [pow_le_pow_left₀ (by positivity) hA 2]

/-- A competitive value excludes a small colour even when its total is zero. -/
theorem small_colour {p q w B Φ A E : ℝ} {l : ℕ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = w) (hw : 64 ≤ w)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h7 : (1-2/w)*(w/2)^3/4 * (w/2+2)^l ≤ Φ)
    (h8 : Φ ≤ B*Real.exp (-(1/(q+2)+1/(p+2))*E)*A)
    (h9 : B ≤ (2+2*p*q/w)^l) (hsize : A ≤ 2^l) : w/8 < q := by
  have hw0 : 0 < w := by linarith
  have hc : 1 < (1-2/w)*(w/2)^3/4 := by
    have hc1 : 1/2 ≤ 1-2/w := by
      have : 2/w ≤ 1/2 := (div_le_iff₀ hw0).2 (by linarith)
      linarith
    have hc2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32)
      (show 32 ≤ w/2 by linarith) 3
    linarith only [mul_le_mul hc1 hc2 (by norm_num) (by linarith)]
  by_contra! hsmall
  have hpq : p*q ≤ 7*w^2/64 := by
    have hq' : q ≤ 7*w/8 := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hsmall) (sub_nonneg.mpr hq'),
      congrArg (fun a : ℝ => a*q) hs]
  have hk : (2+2*p*q/w)*2 ≤ w/2+2 := by
    have : 2*p*q/w ≤ 7*w/32 := (div_le_iff₀ hw0).2 (by linarith only [hpq])
    linarith
  have hex : Real.exp (-(1/(q+2)+1/(p+2))*E) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hE)
  have hPhi : Φ ≤ (w/2+2)^l := by
    calc
      Φ ≤ _ := h8
      _ ≤ B * 1 * A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex hB) hA
      _ ≤ (2+2*p*q/w)^l * 2^l := by
        rw [mul_one]
        exact mul_le_mul h9 hsize hA (by positivity)
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hk l
  exact (not_lt_of_ge (h7.trans hPhi)) (by
    simpa using mul_lt_mul_of_pos_right hc (show 0 < (w/2+2)^l by positivity))

/-- The scalar cancellation step combining (7), (8), (9) with the two-entry bounds. -/
theorem joint {p q w B Φ A E : ℝ} {l : ℕ}
    (hpq : q ≤ p) (hq : 0 < q) (hs : p+q = w) (hw : 64 ≤ w)
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h7 : (1-2/w)*(w/2)^3/4 * (w/2+2)^l ≤ Φ)
    (h8 : Φ ≤ B*Real.exp (-(1/(q+2)+1/(p+2))*E)*A)
    (h9 : B ≤ (w/2+2)^l*Real.exp (-((p-q)^2)/(w+4)))
    (hsize : A ≤ (w/2+2)^4/16*Real.exp (Real.log 2*(1/p+1/q)*E)) :
    w/(w+4)*((p-q)/w)^2 + (q/(q+2)-Real.log 2)*(E/(p*q)) ≤
      1/w * Real.log (w/8 * (1+4/w)^4 / (1-2/w)) := by
  have hp := hq.trans_le hpq
  have hw0 : 0 < w := by linarith
  have hd : 0 < 1-2/w := sub_pos.mpr ((div_lt_iff₀ hw0).2 (by linarith))
  have hLambda : q/(q+2)*(1/p+1/q) ≤ 1/(q+2)+1/(p+2) := by
    field_simp
    linarith only [hpq]
  let D := w/(w+4)*((p-q)/w)^2 + (q/(q+2)-Real.log 2)*(E/(p*q))
  have hid : w*D = (p-q)^2/(w+4) + (q/(q+2)-Real.log 2)*(1/p+1/q)*E := by
    have h1 : w * (w/(w+4)*((p-q)/w)^2) = (p-q)^2/(w+4) := by
      field_simp
    have h2 : w * (E/(p*q)) = (1/p+1/q)*E := by
      field_simp
      rw [← hs]
      ring
    unfold D
    rw [mul_add,h1,mul_left_comm w, h2, mul_assoc (q/(q+2)-Real.log 2)]
  have hExp : -((p-q)^2)/(w+4) + (-(1/(q+2)+1/(p+2))*E)
        + Real.log 2*(1/p+1/q)*E ≤ -(w*D) := by
    rw [hid, neg_div]
    linarith only [mul_le_mul_of_nonneg_right hLambda hE]
  have hc : (1-2/w)*(w/2)^3/4 ≤ (w/2+2)^4/16*Real.exp (-(w*D)) := by
    apply le_of_mul_le_mul_right _ (show 0 < (w/2+2)^l by positivity)
    refine (h7.trans h8).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le)
      hsize hA (by positivity)).trans ?_
    rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, mul_mul_mul_comm,
      ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hratio : (w/2+2)^4/16 / ((1-2/w)*(w/2)^3/4) = w/8 * (1+4/w)^4 / (1-2/w) := by
    field_simp
    ring
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hw0).2
  change D*w ≤ _
  rw [mul_comm D, ← hratio]
  apply (Real.le_log_iff_exp_le (by positivity)).2
  rw [Real.exp_neg, ← div_eq_mul_inv] at hc
  exact (le_div_iff₀ (by positivity)).2
    (by rw [mul_comm]; exact (le_div_iff₀ (Real.exp_pos _)).1 hc)

/-- From the finite layer product and the lower comparison (7) to both
the small-colour exclusion and the left inequality of (10). -/
theorem balance10 {w : ℝ} (hw : 64 ≤ w) (hs : mass s x + mass t y = w)
    (hpq : mass t y ≤ mass s x) (hd : degreeTwo s t R) (he : degreeTwo t s (flip R))
    (h7 : (1-2/w)*(w/2)^3/4 * (w/2+2)^(count s x + count t y) ≤ phi s t x y R) :
    w/8 < mass t y ∧
    w/(w+4)*((mass s x - mass t y)/w)^2 +
      (mass t y/(mass t y+2)-Real.log 2)*(missing s t x y R/(mass s x * mass t y)) ≤
      1/w * Real.log (w/8 * (1+4/w)^4 / (1-2/w)) := by
  have hp := mass_nonneg s x
  have hq := mass_nonneg t y
  have hA := mul_nonneg (sizes_nonneg s x) (sizes_nonneg t y)
  have hE := missing_nonneg s t x y R
  have h8 := bound8 s t x y R
  have h9 := bound9 (m := count s x) (n := count t y) rfl rfl hs (by linarith)
  have hsize : sizes s x * sizes t y ≤ 2^(count s x + count t y) := by
    rw [pow_add]
    exact mul_le_mul (sizes_pow s x) (sizes_pow t y) (sizes_nonneg t y) (by positivity)
  have hq8 := small_colour hp hq hs hw (by positivity) hA hE h7 h8 h9.1 hsize
  have hq' : 0 < mass t y := by linarith
  exact ⟨hq8, joint hpq hq' hs hw hA hE h7 h8 (h9.1.trans h9.2)
    (size_product s t x y R hs (hq'.trans_le hpq) hq' hd he)⟩

/-- Every neighbourhood has at most two entries; bound both by the maximum U. -/
theorem missing_max {U : ℝ} (hU : 0 ≤ U) (hmax : ∀ i ∈ s, (x i:ℝ) ≤ U)
    (hd : degreeTwo t s (flip R)) :
    mass t y * (mass s x - 2*U) ≤ missing s t x y R := by
  rw [missing_comm, missing_sum]
  rw [show mass t y = ∑ j ∈ t, (y j:ℝ) from Nat.cast_sum _ _, sum_mul]
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sub_le_sub_left
  let a := s.filter (flip R j ·)
  have hcard : (a.card : ℝ) ≤ 2 := by exact_mod_cast (hd j hj)
  calc
    mass a x = ∑ i ∈ a, (x i:ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _i ∈ a, U := sum_le_sum fun i hi => hmax i (mem_filter.mp hi).1
    _ = (a.card:ℝ)*U := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hU

/-- Every missing pair contributes its own product to the finite sum. -/
theorem missing_pair {i : α} {j : β} (hi : i ∈ s) (hj : j ∈ t) (h : ¬ R i j = true) :
    (x i:ℝ)*y j ≤ missing s t x y R := by
  unfold missing
  have hp (a : α) (b : β) : 0 ≤ if R a b then (0:ℝ) else (x a:ℝ)*y b := by
    split <;> positivity
  refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => hp a b) hi)
  simpa only [if_neg h] using (single_le_sum (fun b _ => hp i b) hj)

end Balance
end P285
