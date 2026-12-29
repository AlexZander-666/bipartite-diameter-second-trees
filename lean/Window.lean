import Budget
import Outer
import Split
import Domain
namespace P285

theorem near_split {p q w : ℕ} (hw : 64 ≤ w) (hs : p+q=w) :
    99/100 * (((p:ℝ)+2)^2*((q:ℝ)+1)/4*((q+2:ℝ)^p*(p+2:ℝ)^q)) < (second w : ℝ) := by
  have hy : 32 ≤ Y w := by unfold Y; omega
  have hyx : Y w ≤ X w := by unfold X Y; omega
  have hxy : X w ≤ Y w+1 := by unfold X Y; omega
  have hx : u w + v w = X w := by unfold u v; omega
  have hu : u w ≤ v w := by unfold u v; omega
  have hv : v w ≤ u w + 1 := by unfold u v; omega
  have hi := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 99
    (split_max (show p+q=X w+Y w by unfold X Y; omega) hy hyx hxy hx hu hv))
    (split_near_center hy hyx hx hu hv)
  have he : splitS (u w) (v w) (X w) (Y w) = second w := by
    unfold second D splitS
    ac_rfl
  rw [he] at hi
  have h : (99:ℝ)*splitH4 p q < 400*(second w : ℝ) := by exact_mod_cast hi
  unfold splitH4 at h
  push_cast at h
  linarith

theorem wing_factor {p q k z : ℝ} (hp : 32 ≤ p) (hq : 0 ≤ q) (hpq : q ≤ p)
    (hk : 1 ≤ k) (hn : ∃ n : ℕ, k = n) (hzk : k ≤ z) (hz : z ≤ p) (hkq : k ≤ q) :
    (z+1)*(k+1)*(p+1-z)*(q+1-k)*Real.exp (-(1/(q+2)+1/(p+2))*(z*k)) <
      99/100 * ((p+2)^2*(q+1)/4) := by
  let t := (z+1)/(p+2)
  have hp0 : 0 < p+2 := by linarith
  have hq0 : 0 < q+1 := by linarith
  have hq2 : 0 < q+2 := by linarith
  have hkt : k/(p+2) ≤ t := (div_le_div_iff_of_pos_right hp0).2 (by linarith)
  have ht : 0 ≤ t := le_trans (by exact div_nonneg (by linarith) hp0.le) hkt
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_iff₀ hp0).2 (by linarith))
  have hL : 2/(p+2) ≤ 1/(q+2)+1/(p+2) := by
    have := one_div_le_one_div_of_le hq2 (show q+2 ≤ p+2 by linarith)
    linear_combination this
  have ha : 1-k/(q+1) ≤ Real.exp (-k/(p+2)) := by
    have := div_le_div_of_nonneg_left (show 0 ≤ k by linarith) hq0
      (show q+1 ≤ p+2 by linarith)
    linear_combination this + Real.add_one_le_exp (-k/(p+2))
  have hb : (1-k/(q+1))*Real.exp (-(1/(q+2)+1/(p+2))*(z*k)) ≤
      Real.exp (-2*k*t+k/(p+2)) := by
    refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hL (show 0 ≤ z*k from
      mul_nonneg (by linarith) (by linarith))
    unfold t
    linear_combination h
  have hF := outer13 ht (by linarith : 34 ≤ p+2) hk hn hkt
    (mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*(k+1)*t*(1-t) by
      have : 0 < k := by linarith
      positivity))
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hF
    (show 0 < (p+2)^2*(q+1)/4 by positivity))
  unfold t
  field_simp
  ring

theorem final_factor {p q k z T : ℝ} (hp : 32 ≤ p) (hq : 0 ≤ q) (hpq : q ≤ p)
    (hk : 0 ≤ k) (hn : ∃ n : ℕ, k = n) (hzk : k ≤ z) (hz : z ≤ p) (hkq : k ≤ q)
    (hT : ∃ n : ℕ, T = n)
    (h : 99/100 * ((p+2)^2*(q+1)/4) <
      (z+1)*(k+1)*(p+1-z)*(q+1-k)*Real.exp (-(1/(q+2)+1/(p+2))*(z*k)) *
        Real.exp (-T/45)) : T = 0 ∧ k = 0 := by
  obtain ⟨n,rfl⟩ := hT
  obtain ⟨m,rfl⟩ := hn
  have hq1 : 0 < q+1 := by linarith
  have hp2 : 0 < p+2 := by linarith
  have hn0 : (0:ℝ) ≤ n := by positivity
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero, zero_add, mul_one,sub_zero,mul_zero,Real.exp_zero] at h
    refine ⟨?_,by simp⟩
    by_contra hne
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by
      by_contra! e
      exact hne (by simp [show n = 0 by omega]))
    have he : Real.exp (-(n:ℝ)/45) ≤ 99/100 := by
      rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp ((n:ℝ)/45)]
    have hh : (z+1)*(p+1-z) ≤ (p+2)^2/4 := by nlinarith [sq_nonneg (p-2*z)]
    have hl : 0 < z+1 := by linarith
    have hr : 0 < p+1-z := by linarith
    have := mul_le_mul (mul_le_mul_of_nonneg_right hh hq1.le) he (Real.exp_pos _).le
      (by positivity)
    linarith
  · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have H := wing_factor hp hq hpq hm1 ⟨m,rfl⟩ hzk hz hkq
    have hn' : Real.exp (-(n:ℝ)/45) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hl : 0 < z+1 := by linarith
    have hr : 0 < p+1-z := by linarith
    have hr' : 0 < q+1-(m:ℝ) := by linarith
    exact False.elim (h.not_ge ((mul_le_of_le_one_right (by positivity) hn').trans H.le))

theorem remaining {p q a b U V T : ℕ} {E : ℝ}
    (hw : 64 ≤ p+q) (hpq : q ≤ p) (hU : U+a ≤ p) (hV : V+b ≤ q)
    (hE : (a:ℝ)*b+(↑(min U V):ℝ)*T ≤ E)
    (hloss : 13/18 < (1/((q:ℝ)+2)+1/(p+2:ℝ))*min (U:ℝ) (V:ℝ))
    (h8 : (second (p+q) : ℝ) ≤
      ((q+2:ℝ)^p*(p+2:ℝ)^q) * Real.exp (-(1/(q+2:ℝ)+1/(p+2:ℝ))*E) *
        ((1+(U:ℝ))*(1+V)*(1+a)*(1+b)*2^T)) :
    T = 0 ∧ min a b = 0 := by
  let z : ℝ := ↑(max a b)
  let k : ℝ := ↑(min a b)
  let L := 1/((q:ℝ)+2)+1/(p+2:ℝ)
  let B := (q+2:ℝ)^p*(p+2:ℝ)^q
  have hp : (32:ℝ) ≤ p := by exact_mod_cast (show 32 ≤ p by omega)
  have hq : (0:ℝ) ≤ q := by positivity
  have hpq' : (q:ℝ) ≤ p := by exact_mod_cast hpq
  have hz : z ≤ p := by unfold z; exact_mod_cast (show max a b ≤ p by omega)
  have hk : k ≤ q := by unfold k; exact_mod_cast (show min a b ≤ q by omega)
  have hk0 : 0 ≤ k := by unfold k; positivity
  have hzk : k ≤ z := by unfold k z; exact_mod_cast (show min a b ≤ max a b by omega)
  have hu : (U:ℝ)+a ≤ p := by exact_mod_cast hU
  have hv : (V:ℝ)+b ≤ q := by exact_mod_cast hV
  have hsize : (1+(U:ℝ))*(1+V) ≤ ((p:ℝ)+1-z)*(q+1-k) := by
    refine (mul_le_mul (show 1+(U:ℝ) ≤ p+1-(a:ℝ) by linarith)
      (show 1+(V:ℝ) ≤ q+1-(b:ℝ) by linarith) (by positivity) (by linarith)).trans ?_
    rcases le_total a b with h|h
    · unfold z k
      rw [max_eq_right h,min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpq')
        (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]
    · unfold z k
      rw [max_eq_left h,min_eq_right h]
  have hab : (a:ℝ)*b = z*k ∧ (1+(a:ℝ))*(1+b) = (z+1)*(k+1) := by
    unfold z k
    rcases le_total a b with h|h
    · rw [max_eq_right h,min_eq_left h]
      constructor <;> ring
    · rw [max_eq_left h,min_eq_right h]
      constructor <;> ring
  rw [Nat.cast_min] at hE
  have he := budget_exterior (by unfold L; positivity : 0 ≤ L)
    (by positivity : (0:ℝ) ≤ T) hloss hE (n := T) rfl (A := (2:ℝ)^T) le_rfl
  rw [hab.1] at he
  have hB : 0 < B := by unfold B; positivity
  have hza : 0 < z+1 := by linarith
  have H : 99/100 * (((p:ℝ)+2)^2*(q+1)/4) <
      (z+1)*(k+1)*(p+1-z)*(q+1-k)*Real.exp (-L*(z*k))*Real.exp (-(T:ℝ)/45) := by
    apply lt_of_mul_lt_mul_right _ hB.le
    calc
      _ = 99/100 * (((p:ℝ)+2)^2*(q+1)/4*B) := by ring
      _ < _ := near_split hw rfl
      _ ≤ _ := h8
      _ = ((1+(U:ℝ))*(1+V))*(2^T*Real.exp (-L*E))*((z+1)*(k+1))*B := by
        rw [← hab.2]
        unfold L B
        ring
      _ ≤ ((p+1-z)*(q+1-k))*(Real.exp (-(T:ℝ)/45)*Real.exp (-L*(z*k)))*
            ((z+1)*(k+1))*B := by
        have hh : 0 < (p:ℝ)+1-z := by linarith
        have hh' : 0 < (q:ℝ)+1-k := by linarith
        gcongr
      _ = _ := by ring
  have h := final_factor hp hq hpq' hk0 ⟨min a b,rfl⟩ hzk hz hk ⟨T,rfl⟩ H
  unfold k at h
  exact_mod_cast h
end P285
