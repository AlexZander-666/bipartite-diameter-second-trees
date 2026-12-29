import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! §3. Work with 4H so every comparison is an exact integer inequality. -/
namespace P285

def splitH4 (t b : ℕ) := (t + 2)^2 * (b + 1) * ((b + 2)^t * (t + 2)^b)

def splitS (u v X Y : ℕ) := u * (v + 2) * (Y + 1) * ((Y + 2)^X * (X + 2)^Y)

variable {x y p q i j k t b X Y u v : ℕ}

/-- Pair the common powers; the remaining small base is bounded separately. -/
private theorem pairedPowers (hprod : x * y ≤ p * q) (hx : x ≤ p) (hy : x ≤ q)
    (hi : i ≤ j) (hk : i ≤ k) :
    y^i * x^((j - i) + i + (k - i)) ≤ p^j * q^k :=
  calc
    _ = (x * y)^i * (x^(j-i) * x^(k-i)) := by ring
    _ ≤ (p * q)^i * (p^(j-i) * q^(k-i)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hprod _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _))
    _ = p^((j-i)+i) * q^((k-i)+i) := by ring
    _ = _ := congr (congrArg (· * ·) (congrArg (p ^ ·) (Nat.sub_add_cancel hi)))
      (congrArg (q ^ ·) (Nat.sub_add_cancel hk))

private theorem pairBound {z : ℕ} (hprod : x * y ≤ p * q) (hx : x ≤ p) (hy : x ≤ q)
    (hi : i ≤ j) (hk : i ≤ k) (hs : i + z = j + k) :
    y^i * x^z ≤ p^j * q^k :=
  have he : (j - i) + i + (k - i) = z := by omega
  he ▸ pairedPowers hprod hx hy hi hk

private theorem baseBound (hs : x + y = p + q) (hx : x ≤ p) (hq : p ≤ q) :
    x * y ≤ p * q := by
  nlinarith [congrArg (x * ·) hs, Nat.le_trans hx hq]

private theorem split_left_bound (hs : t + b = X + Y) (hY : Y ≤ X)
    (hX : X ≤ Y + 1) (ht : t < X) :
    splitH4 t b ≤ (X + 1)^2 * (Y + 2) * ((Y + 2)^X * (X + 2)^Y) :=
  have h1 : (t + 2) * (b + 1) ≤ (X + 1) * (Y + 2) :=
    baseBound (by omega) (by omega) (by omega)
  have h2 : (t + 2) * (b + 2) ≤ (Y + 2) * (X + 2) :=
    baseBound (by omega) (by omega) (by omega)
  have h3 : (t + 2)^2 * (b + 1) ≤ (X + 1)^2 * (Y + 2) := by
    nlinarith [Nat.mul_le_mul (show t + 2 ≤ X + 1 by omega) h1]
  Nat.mul_le_mul h3 (pairBound h2 (by omega) (by omega) (by omega) (by omega) hs)

private theorem split_right_bound (hs : t + b = X + Y) (hY : Y ≤ X) (ht : X < t) :
    splitH4 t b ≤ (X + 2)^2 * Y * ((Y + 2)^X * (X + 2)^Y) :=
  have h1 : (b + 2) * (t + 2) ≤ (Y + 2) * (X + 2) :=
    baseBound (by omega) (by omega) (by omega)
  have h2 : (t + 2)^(b+2) * (b + 2)^t ≤ (Y + 2)^(X+1) * (X + 2)^(Y+1) :=
    pairBound h1 (by omega) (by omega) (by omega) (by omega) (by omega)
  calc
    _ = (b + 1) * ((t + 2)^(b+2) * (b + 2)^t) := by unfold splitH4; ring
    _ ≤ Y * ((Y + 2)^(X+1) * (X + 2)^(Y+1)) :=
      Nat.mul_le_mul (by omega) h2
    _ = (Y + 2) * (Y * (X + 2) * ((Y + 2)^X * (X + 2)^Y)) := by ring
    _ ≤ (X + 2) * (Y * (X + 2) * ((Y + 2)^X * (X + 2)^Y)) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem split_coeff (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1) :
    (X + 2)^2 ≤ 4 * u * (v + 2) + 9 := by
  rcases (show v = u ∨ v = u + 1 by omega) with h | h <;> subst v <;> subst X <;> nlinarith

private theorem split_left_gap (hw : 32 ≤ Y) (hY : Y ≤ X) (hX : X ≤ Y + 1)
    (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1) :
    (X + 1)^2 * (Y + 2) < 4 * (u * (v + 2) * (Y + 1)) := by
  nlinarith [Nat.mul_le_mul_right (Y + 1) (split_coeff hx hu hv),
    Nat.mul_le_mul_right (X + 1) hX, Nat.mul_le_mul hY hY, Nat.mul_le_mul_right Y hw]

private theorem split_right_gap (hw : 32 ≤ Y) (hY : Y ≤ X)
    (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1) :
    (X + 2)^2 * Y < 4 * (u * (v + 2) * (Y + 1)) := by
  nlinarith [Nat.mul_le_mul_right (Y + 1) (split_coeff hx hu hv),
    Nat.mul_le_mul hY hY, Nat.mul_le_mul_right Y hw]

/-- The strict split gap for the whole integer interval, with b = w - t. -/
theorem split_gap (hs : t + b = X + Y) (hw : 32 ≤ Y) (hY : Y ≤ X) (hX : X ≤ Y + 1)
    (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1) (hne : t ≠ X) :
    splitH4 t b < 4 * splitS u v X Y :=
  have hpos : 0 < (Y + 2)^X * (X + 2)^Y :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  have h : splitH4 t b < 4 * (u * (v + 2) * (Y + 1)) * ((Y + 2)^X * (X + 2)^Y) :=
    (Nat.lt_or_gt_of_ne hne).elim
      (fun ht => Nat.lt_of_le_of_lt (split_left_bound hs hY hX ht)
        (Nat.mul_lt_mul_of_pos_right (split_left_gap hw hY hX hx hu hv) hpos))
      (fun ht => Nat.lt_of_le_of_lt (split_right_bound hs hY ht)
        (Nat.mul_lt_mul_of_pos_right (split_right_gap hw hY hx hu hv) hpos))
  (Nat.mul_assoc 4 (u * (v + 2) * (Y + 1)) ((Y + 2)^X * (X + 2)^Y)) ▸ h

theorem split_center (hx : u + v = X) (hu : u ≤ v) :
    4 * splitS u v X Y ≤ splitH4 X Y :=
  have h : 4 * (u * (v + 2)) ≤ (X + 2)^2 := by
    nlinarith [congrArg (fun x : ℕ => (x+2)^2) hx]
  calc
    _ = 4 * (u * (v + 2)) * (Y + 1) * ((Y + 2)^X * (X + 2)^Y) := by unfold splitS; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

theorem split_near_center (hw : 32 ≤ Y) (hY : Y ≤ X)
    (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1) :
    99 * splitH4 X Y < 400 * splitS u v X Y :=
  have h : 99 * (X + 2)^2 < 400 * (u * (v + 2)) := by
    nlinarith [split_coeff hx hu hv, Nat.mul_le_mul (Nat.le_trans hw hY) (Nat.le_trans hw hY)]
  have hpos : 0 < (Y + 2)^X * (X + 2)^Y :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
  calc
    _ = 99 * (X + 2)^2 * (Y + 1) * ((Y + 2)^X * (X + 2)^Y) := by unfold splitH4; ring
    _ < 400 * (u * (v + 2)) * (Y + 1) * ((Y + 2)^X * (X + 2)^Y) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)) hpos
    _ = _ := by unfold splitS; ring

theorem split_max (hs : t + b = X + Y) (hw : 32 ≤ Y) (hY : Y ≤ X) (hX : X ≤ Y + 1)
    (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1) :
    splitH4 t b ≤ splitH4 X Y := by
  by_cases he : t = X
  · have hb : b = Y := by omega
    exact he.symm ▸ hb.symm ▸ Nat.le_refl (splitH4 X Y)
  · exact Nat.le_trans (Nat.le_of_lt (split_gap hs hw hY hX hx hu hv he)) (split_center hx hu)

/-- Specialize the split parameters to the ceiling/floor conventions of §1. -/
theorem split_gap_w {w : ℕ} (hw : 64 ≤ w) (ht : t ≤ w) (hne : t ≠ (w + 1) / 2) :
    splitH4 t (w - t) <
      4 * splitS (((w + 1) / 2) / 2) ((((w + 1) / 2) + 1) / 2) ((w + 1) / 2) (w / 2) :=
  split_gap (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hne

/-- Polynomial form of (5), avoiding division and signed differences. -/
theorem split_three_identity (a b c : ℕ) :
    4 * ((a + 1) * (c + 1) * (b + 1) * ((b + 2)^(a+c) * (a+c+2)^b)) +
      (a^2 + c^2) * (b + 1) * ((b + 2)^(a+c) * (a+c+2)^b) =
    splitH4 (a+c) b + 2*a*c * (b + 1) * ((b + 2)^(a+c) * (a+c+2)^b) := by
  unfold splitH4
  ring

theorem split_three_le (a b c : ℕ) :
    4 * ((a + 1) * (c + 1) * (b + 1) * ((b + 2)^(a+c) * (a+c+2)^b)) ≤
      splitH4 (a+c) b :=
  have h : 4 * ((a + 1) * (c + 1)) ≤ (a + c + 2)^2 := by
    rcases Nat.le_total a c with h | h <;> nlinarith
  calc
    _ = 4 * ((a + 1) * (c + 1)) * (b + 1) * ((b + 2)^(a+c) * (a+c+2)^b) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

theorem split_three_lt {a c : ℕ} (hs : a + c + b = X + Y) (hw : 32 ≤ Y) (hY : Y ≤ X)
    (hX : X ≤ Y + 1) (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1)
    (hne : a + c ≠ X) :
    (a + 1) * (c + 1) * (b + 1) * ((b + 2)^(a+c) * (a+c+2)^b) < splitS u v X Y :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (split_three_le a b c)
    (split_gap hs hw hY hX hx hu hv hne))

/-- The first inequality of (6) after clearing denominators and moving the loss term. -/
theorem split_loss (hx : u + v = X) (hu : u ≤ v) (hv : v ≤ u + 1) :
    splitH4 X Y ≤ 4 * splitS u v X Y + 9 * (Y + 1) * ((Y + 2)^X * (X + 2)^Y) :=
  calc
    _ ≤ (4 * u * (v + 2) + 9) * (Y + 1) * ((Y + 2)^X * (X + 2)^Y) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (split_coeff hx hu hv))
    _ = _ := by unfold splitS; ring

end P285

#print axioms P285.split_three_identity
#print axioms P285.split_three_le
#print axioms P285.split_three_lt
#print axioms P285.split_loss
#print axioms P285.split_near_center
#print axioms P285.split_center
#print axioms P285.split_gap
#print axioms P285.split_gap_w
#print axioms P285.split_max

