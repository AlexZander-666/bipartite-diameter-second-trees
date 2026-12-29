import Domain
import Wings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open SimpleGraph
namespace P285
theorem dpos (w : ℕ) : 0 < D w :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))
    (Nat.pow_pos (Nat.succ_pos _))

theorem gap (w : ℕ) : second w < first w :=
  Nat.mul_lt_mul_of_pos_right (wing_gap (u := u w) (v := v w) (by unfold u v; omega)) (dpos w)

theorem fixed_support {a c w : ℕ} (hw : 64 ≤ w) (hs : a+c=X w) :
    second w ≤ (a+1)*(c+1)*D w ↔
      ((a=u w ∧ c=v w) ∨ (a=v w ∧ c=u w)) ∨
      ((a=u w-1 ∧ c=v w+1) ∨ (a=v w+1 ∧ c=u w-1)) := by
  unfold second
  rw [Nat.mul_le_mul_right_iff (dpos w)]
  apply wing_ge_second_iff <;> simp only [u, v, X] at * <;> omega

theorem loss_scale {w : ℕ} (hw : 64 ≤ w) :
    (w+5)*(first w - second w) < first w := by
  have hu : 16 ≤ u w := by unfold u X; omega
  have hw' : w ≤ 4*u w+3 := by unfold u X; omega
  have hv : u w ≤ v w := by unfold u v; omega
  have hv' : v w ≤ u w+1 := by unfold u v; omega
  have hp : (u w + 1)*(v w + 1) ≤ u w*(v w+2)+2 := by nlinarith
  have hlt : (w+5)*2 < (u w+1)*(v w+1) := by
    nlinarith [Nat.mul_le_mul hu (show 0 ≤ u w from Nat.zero_le _),
      Nat.mul_le_mul_left (u w) hv, Nat.mul_le_mul_left (u w) hu]
  unfold first second
  rw [← Nat.sub_mul, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (u w+1)*(v w+1)-u w*(v w+2) ≤ 2 by omega)) hlt)
    (dpos w)

theorem loss_excludes {w t : ℕ} (hw : 64 ≤ w)
    (h : first w ≤ (w+5)*(first w - t)) : t < second w := by
  by_contra! ht
  exact (loss_scale hw).not_ge (le_trans h (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ht _)))

theorem end_excludes {w t : ℕ} (hw : 64 ≤ w)
    (h : 2*t ≤ first w) : t < second w := by
  apply loss_excludes hw
  nlinarith [show first w ≤ 2*(first w-t) by omega,
    Nat.mul_le_mul_right (first w-t) (show 2 ≤ w+5 by omega)]

variable {V : Type} [Finite V]
theorem saturation {G J : SimpleGraph V} {w : ℕ} (hw : 64 ≤ w)
    (h : G ≤ J) (hc : J.Connected) (hG : second w ≤ tau G)
    (hj : tau J = first w ∨ tau J ≤ second w)
    (he : tau J = first w → ∀ e ∈ J.edgeSet,
      first w ≤ (w+5)*(first w - tau (J.deleteEdges {e}))) : G = J := by
  by_contra hne
  have hlt := tau_strict (lt_of_le_of_ne h hne) hc
  rcases hj with hmax | hs
  · have hn : ¬ J.edgeSet ⊆ G.edgeSet := fun hs ↦
      hne (le_antisymm h (fun x y ha ↦ @hs s(x,y) ha))
    obtain ⟨e, hJ, hnot⟩ := Set.not_subset.mp hn
    have hdel : G ≤ J.deleteEdges {e} := by
      intro a b hab
      refine deleteEdges_adj.mpr ⟨h hab, fun hs ↦ hnot ?_⟩
      rw [← Set.mem_singleton_iff.mp hs]
      exact hab
    exact (loss_excludes hw (he hmax e hJ)).not_ge (le_trans hG (tau_mono hdel))
  · exact hlt.not_ge (le_trans hs hG)
end P285
