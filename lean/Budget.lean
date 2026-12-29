import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace P285

/-- Fourth order Taylor lower bound at 7/10. -/
theorem budget_log_two : Real.log 2 < 7/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).2
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := 7/10) (by norm_num) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Upper bound for the right hand side of (10) on the entire half-line. -/
theorem budget_log_bound {w : ℝ} (hw : 64 ≤ w) :
    1/w * Real.log (w/8 * (1+4/w)^4 / (1-2/w)) < 3/80 := by
  have hw0 : 0 < w := by linarith
  have h4 : 1 + 4/w ≤ 17/16 := by
    have : 4/w ≤ 1/16 := (div_le_iff₀ hw0).2 (by linarith)
    linarith
  have h2 : 31/32 ≤ 1 - 2/w := by
    have : 2/w ≤ 1/32 := (div_le_iff₀ hw0).2 (by linarith)
    linarith
  have hd : 0 < 1 - 2/w := by linarith
  have hcmp : w/8 * (1+4/w)^4 / (1-2/w) ≤ w/64 * (83521/7936) := by
    calc
      _ ≤ w/8 * (17/16)^4 / (31/32) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 4)
          (by positivity)) (by norm_num) h2
      _ = _ := by ring
  have he1 : (27:ℝ)/10 < Real.exp 1 := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have he2 : (37:ℝ)/25 ≤ Real.exp (2/5) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 2/5) (by norm_num) 3)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hc : Real.log (83521/7936) < 12/5 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 83521/7936)).2
    rw [show (12:ℝ)/5 = (1+1)+2/5 by norm_num, Real.exp_add, Real.exp_add]
    exact lt_of_lt_of_le (by norm_num : (83521:ℝ)/7936 < 27/10 * (27/10) * (37/25))
      (mul_le_mul (mul_le_mul he1.le he1.le (by norm_num) (Real.exp_pos _).le) he2
        (by norm_num) (by positivity))
  have hlog := Real.log_le_log (by positivity) hcmp
  rw [Real.log_mul (by positivity) (by norm_num)] at hlog
  rw [one_div, inv_mul_eq_div]
  apply (div_lt_iff₀ hw0).2
  linarith only [hlog, hc, Real.log_le_sub_one_of_pos (show 0 < w/64 by positivity), hw]

/-- The integrality step for the smaller colour. -/
theorem budget_round {q : ℝ} (hint : ∃ n : ℕ, q = n) (hq : 128/5 < q) :
    26 ≤ q := by
  obtain ⟨n, rfl⟩ := hint
  have hn : (25:ℝ) < n := by linarith
  have hn' : 25 < n := by exact_mod_cast hn
  exact_mod_cast (show 26 ≤ n from hn')

/-- From the first inequality in (10) to (11). -/
theorem budget10_11 {p q w E : ℝ} (hw : 64 ≤ w) (hs : p+q = w)
    (hpq : q ≤ p) (hq : w/8 < q) (hint : ∃ n : ℕ, q = n) (hE : 0 ≤ E)
    (hb : w/(w+4)*((p-q)/w)^2 + (q/(q+2)-Real.log 2)*(E/(p*q)) ≤
      1/w * Real.log (w/8 * (1+4/w)^4 / (1-2/w))) :
    26 ≤ q ∧ E/(p*q) + 4*((p-q)/w)^2 < 1/6 := by
  have hw0 : 0 < w := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := hq0.trans_le hpq
  have ht := hb.trans_lt (budget_log_bound hw)
  have hr : 0 ≤ E/(p*q) := by positivity
  have hw' : 16/17 ≤ w/(w+4) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hA := mul_le_mul_of_nonneg_right hw' (sq_nonneg ((p-q)/w))
  have hq' : 7/10 ≤ q/(q+2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hB := mul_nonneg (sub_nonneg.mpr (budget_log_two.le.trans hq')) hr
  have hh2 : ((p-q)/w)^2 < 1/25 := by linarith only [hA,hB,ht]
  have hh : (p-q)/w < 1/5 := by
    by_contra! h
    linarith only [hh2, pow_le_pow_left₀ (by norm_num) h 2]
  have h26 := budget_round hint (by linarith only [(div_lt_iff₀ hw0).1 hh, hs, hw])
  have hratio : 13/14 ≤ q/(q+2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hc : 9/40 ≤ q/(q+2) - Real.log 2 := by linarith only [hratio,budget_log_two]
  refine ⟨h26, ?_⟩
  linarith only [hA, mul_le_mul_of_nonneg_right hc hr, sq_nonneg ((p-q)/w), ht]

/-- Both leading layers retain a fixed fraction, also when either maximum is tied. -/
theorem budget_maxima {p q E U V h : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : E/(p*q) + 4*h^2 < 1/6)
    (hU : q*(p-2*U) ≤ E) (hV : p*(q-2*V) ≤ E) :
    (1-E/(p*q))*p/2 ≤ U ∧ (1-E/(p*q))*q/2 ≤ V ∧
    5*p/12 < U ∧ 5*q/12 < V ∧ E < U*V := by
  have hr : E/(p*q) < 1/6 := by linarith only [hb,sq_nonneg h]
  have hE := (div_lt_iff₀ (mul_pos hp hq)).1 hr
  have hu : (1-E/(p*q))*p/2 ≤ U := by
    field_simp
    linarith only [hU]
  have hv : (1-E/(p*q))*q/2 ≤ V := by
    field_simp
    linarith only [hV]
  have hpu : 5*p/12 < U := by linarith only [hu, mul_lt_mul_of_pos_right hr hp]
  have hqv : 5*q/12 < V := by linarith only [hv, mul_lt_mul_of_pos_right hr hq]
  refine ⟨hu, hv, hpu, hqv, ?_⟩
  calc
    E < (5*p/12)*(5*q/12) := by linarith only [hE, mul_pos hp hq]
    _ < U*V := mul_lt_mul_of_pos_right hpu (by positivity) |>.trans
      (mul_lt_mul_of_pos_left hqv (lt_trans (by positivity) hpu))

/-- A nonadjacent pair would contribute its entire product to E. -/
theorem budget_adjacent {p q E U V h : ℝ} {Adjacent : Prop}
    (hp : 0 < p) (hq : 0 < q) (hb : E/(p*q) + 4*h^2 < 1/6)
    (hU : q*(p-2*U) ≤ E) (hV : p*(q-2*V) ≤ E)
    (hmiss : ¬Adjacent → U*V ≤ E) : Adjacent := by
  by_contra hn
  exact (budget_maxima hp hq hb hU hV).2.2.2.2.not_ge (hmiss hn)

/-- Lower bound on the coefficient used in (10) and in the exterior loss. -/
theorem budget_lambda {p q : ℝ} (hq : 0 < q) (hpq : q ≤ p) :
    q/(q+2)*(1/p + 1/q) ≤ 1/(q+2) + 1/(p+2) := by
  have hp := hq.trans_le hpq
  field_simp
  linarith only [hpq]

/-- Loss for each unit of excess outside the four positions in §4.3. -/
theorem budget_loss {p q w E U V : ℝ} (hs : p+q = w)
    (hpq : q ≤ p) (hq26 : 26 ≤ q) (hb : E/(p*q) + 4*((p-q)/w)^2 < 1/6)
    (hU : q*(p-2*U) ≤ E) (hV : p*(q-2*V) ≤ E) :
    13/18 < (1/(q+2) + 1/(p+2))*min U V := by
  have hq : 0 < q := by linarith
  have hp := hq.trans_le hpq
  have hw : 0 < w := by linarith
  obtain ⟨hu,hv,_⟩ := budget_maxima hp hq hb hU hV
  have hr : 0 < 1-E/(p*q) := by linarith only [hb,sq_nonneg ((p-q)/w)]
  have hm : (1-E/(p*q))*q/2 ≤ min U V := by
    exact le_min ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpq hr.le) (by norm_num : (0:ℝ) ≤ 2)).trans hu) hv
  have ha : 13/14 ≤ q/(q+2) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hh : 0 ≤ (p-q)/w := div_nonneg (sub_nonneg.mpr hpq) hw.le
  have hden : 0 < 1 + (p-q)/w := by positivity
  have hfrac : 7/9 < (1-E/(p*q))/(1+(p-q)/w) := by
    apply (lt_div_iff₀ hden).2
    linarith only [hb,sq_nonneg ((p-q)/w-7/72)]
  have hid : (1/p+1/q)*(q/2)*(1+(p-q)/w) = 1 := by
    field_simp
    rw [← hs]
    ring
  calc
    13/18 = 13/14*(7/9) := by norm_num
    _ < 13/14 * ((1-E/(p*q))/(1+(p-q)/w)) :=
      mul_lt_mul_of_pos_left hfrac (by norm_num)
    _ ≤ q/(q+2) * ((1-E/(p*q))/(1+(p-q)/w)) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = q/(q+2)*(1/p+1/q) * ((1-E/(p*q))*q/2) := by
      rw [show (1-E/(p*q))/(1+(p-q)/w) = (1-E/(p*q))*((1/p+1/q)*(q/2)) by
        apply (div_eq_iff hden.ne').2
        rw [mul_assoc, hid, mul_one]]
      ring
    _ ≤ _ := mul_le_mul (budget_lambda hq hpq) hm (by positivity) (by positivity)

/-- The exterior factors are absorbed by the exponential loss. -/
theorem budget_exterior {L U V T E a b : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hloss : 13/18 < L*min U V) (hE : a*b + min U V*T ≤ E) {A : ℝ} {n : ℕ}
    (hTn : T = n) (hA : A ≤ 2^n) :
    A * Real.exp (-L*E) ≤ Real.exp (-T/45) * Real.exp (-L*(a*b)) := by
  have hpow : (2:ℝ)^n = Real.exp (T*Real.log 2) := by
    rw [hTn, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    _ ≤ (2:ℝ)^n * Real.exp (-L*E) := mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ ≤ _ := by
      rw [hpow, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hE hL,
        mul_le_mul_of_nonneg_right hloss.le hT,
        mul_le_mul_of_nonneg_left budget_log_two.le hT]

end P285
