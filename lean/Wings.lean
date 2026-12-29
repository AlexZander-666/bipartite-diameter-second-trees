import Init

/-! Integer wing products for §5. The two variables are the excesses. -/
namespace P285

private theorem wingShift {x y t : Nat} (hxy : x < y) (ht : 0 < t) :
    x * (y + t) < (x + t) * y :=
  calc
    _ = x * y + x * t := Nat.mul_add _ _ _
    _ < x * y + y * t := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxy ht) _
    _ = x * y + t * y := congrArg (x * y + ·) (Nat.mul_comm _ _)
    _ = _ := (Nat.add_mul _ _ _).symm

theorem wing_gap {u v : Nat} (huv : u ≤ v) :
    u * (v + 2) < (u + 1) * (v + 1) :=
  wingShift (x := u) (y := v + 1) (t := 1) (Nat.lt_succ_of_le huv) (Nat.zero_lt_succ _)

variable {a c u v : Nat}

private theorem wingFar (hs : a + c = u + v) (huv : u ≤ v) (ha : a + 1 < u) :
    (a + 1) * (c + 1) < u * (v + 2) :=
  let t := u - (a + 1)
  have ht : 0 < t := Nat.sub_pos_of_lt ha
  have hxy : a + 1 < v + 2 := Nat.lt_trans ha (Nat.lt_of_le_of_lt huv (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)))
  have hrest : c + 1 = v + 2 + t := by omega
  calc
    _ = (a + 1) * (v + 2 + t) := congrArg ((a + 1) * ·) hrest
    _ < (a + 1 + t) * (v + 2) := wingShift hxy ht
    _ = _ := congrArg (· * (v + 2)) (Nat.add_sub_of_le (Nat.le_of_lt ha))

private theorem wingCases (hs : a + c = u + v) (huv : u ≤ v) (hv : v ≤ u + 1)
    (hp : u * (v + 2) ≤ (a + 1) * (c + 1)) :
    ((a = u ∧ c = v) ∨ (a = v ∧ c = u)) ∨
    ((a = u - 1 ∧ c = v + 1) ∨ (a = v + 1 ∧ c = u - 1)) :=
  have ha : ¬ (a + 1 < u) := fun h => Nat.not_le_of_gt (wingFar hs huv h) hp
  have hc : ¬ (c + 1 < u) := fun h =>
    Nat.not_le_of_gt (wingFar ((Nat.add_comm c a).trans hs) huv h)
      (Nat.le_trans hp (Nat.le_of_eq (Nat.mul_comm _ _)))
  by omega

private theorem wingBalanced (h : (a = u ∧ c = v) ∨ (a = v ∧ c = u)) :
    (a + 1) * (c + 1) = (u + 1) * (v + 1) :=
  match h with
  | .inl ⟨rfl, rfl⟩ => rfl
  | .inr ⟨rfl, rfl⟩ => Nat.mul_comm _ _

private theorem wingNext (hu : 1 ≤ u)
    (h : (a = u - 1 ∧ c = v + 1) ∨ (a = v + 1 ∧ c = u - 1)) :
    (a + 1) * (c + 1) = u * (v + 2) :=
  have aux : (u - 1 + 1) * (v + 2) = u * (v + 2) :=
    congrArg (· * (v + 2)) (Nat.sub_add_cancel hu)
  Or.elim h (fun ⟨ha, hc⟩ => ha.symm ▸ hc.symm ▸ aux)
    (fun ⟨ha, hc⟩ => ha.symm ▸ hc.symm ▸ (Nat.mul_comm _ _).trans aux)

theorem wing_ge_second_iff (hs : a + c = u + v) (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ u + 1) :
    u * (v + 2) ≤ (a + 1) * (c + 1) ↔
      ((a = u ∧ c = v) ∨ (a = v ∧ c = u)) ∨
      ((a = u - 1 ∧ c = v + 1) ∨ (a = v + 1 ∧ c = u - 1)) :=
  ⟨wingCases hs huv hv, fun h =>
    h.elim (fun p => Nat.le_trans (Nat.le_of_lt (wing_gap huv)) (Nat.le_of_eq (wingBalanced p).symm))
      (fun p => Nat.le_of_eq (wingNext hu p).symm)⟩

theorem wing_eq_max_iff (hs : a + c = u + v) (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ u + 1) :
    (a + 1) * (c + 1) = (u + 1) * (v + 1) ↔
      ((a = u ∧ c = v) ∨ (a = v ∧ c = u)) :=
  ⟨fun h =>
    have hp := Nat.le_trans (Nat.le_of_lt (wing_gap huv)) (Nat.le_of_eq h.symm)
    (wingCases hs huv hv hp).elim id (fun p =>
      False.elim (Nat.ne_of_lt (wing_gap huv) ((wingNext hu p).symm.trans h))),
    wingBalanced⟩

theorem wing_eq_second_iff (hs : a + c = u + v) (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ u + 1) :
    (a + 1) * (c + 1) = u * (v + 2) ↔
      ((a = u - 1 ∧ c = v + 1) ∨ (a = v + 1 ∧ c = u - 1)) :=
  ⟨fun h => (wingCases hs huv hv (Nat.le_of_eq h.symm)).elim
    (fun p => False.elim (Nat.ne_of_lt (wing_gap huv) (h.symm.trans (wingBalanced p)))) id,
    wingNext hu⟩

theorem wing_le_max (hs : a + c = u + v) (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ u + 1) : (a + 1) * (c + 1) ≤ (u + 1) * (v + 1) :=
  (Nat.le_total ((a + 1) * (c + 1)) (u * (v + 2))).elim
    (fun hp => Nat.le_trans hp (Nat.le_of_lt (wing_gap huv)))
    (fun hp => (wingCases hs huv hv hp).elim (fun p => Nat.le_of_eq (wingBalanced p))
      (fun p => Nat.le_trans (Nat.le_of_eq (wingNext hu p)) (Nat.le_of_lt (wing_gap huv))))

theorem wing_le_second (hs : a + c = u + v) (hu : 1 ≤ u) (huv : u ≤ v)
    (hv : v ≤ u + 1) (hne : (a + 1) * (c + 1) ≠ (u + 1) * (v + 1)) :
    (a + 1) * (c + 1) ≤ u * (v + 2) :=
  (Nat.le_total ((a + 1) * (c + 1)) (u * (v + 2))).elim id
    (fun hp => (wingCases hs huv hv hp).elim (fun p => False.elim (hne (wingBalanced p)))
      (fun p => Nat.le_of_eq (wingNext hu p)))

theorem wing_second_attained (hu : 1 ≤ u) (v : Nat) :
    (u - 1) + (v + 1) = u + v ∧ (u - 1 + 1) * (v + 1 + 1) = u * (v + 2) :=
  ⟨by omega, congrArg (· * (v + 2)) (Nat.sub_add_cancel hu)⟩

end P285

#print axioms P285.wing_gap
#print axioms P285.wing_ge_second_iff
#print axioms P285.wing_eq_max_iff
#print axioms P285.wing_eq_second_iff
#print axioms P285.wing_le_max
#print axioms P285.wing_le_second
#print axioms P285.wing_second_attained
