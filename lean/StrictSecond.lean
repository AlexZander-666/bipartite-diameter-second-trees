import Four
import Quotient
import Classification
import Window

namespace P285
open Balance

theorem product_identity : Product285 := by
  intro d w hd _ f hr h1 hn
  exact tau_eq_fullProd (by omega : 1 ≤ d) hr (fun _ _ ↦ Iff.rfl)
    (validProfile_of_labels hr h1 hn)

theorem compress : Compression285 := by
  intro d w hd hw m hm hl hS
  let x := fun j ↦ m j - 1
  have h1 : x 1 = 0 := by simp [x,hm.1]
  have hlast : x (d+1) = 0 := by simp [x,hl]
  obtain ⟨i,j,hi,hi',hj,hj',hadj,_,_,_,_,hpq,_,hloss⟩ := peaks hm hl hw hS
  have ha : nextLayer i j = true := nextLayer_iff.mpr hadj
  have hpar : i%2 ≠ j%2 := by omega
  have hs : count (side d i) x + count (side d j) x = w :=
    (side_count d x hpar).trans hm.excess_sum
  obtain ⟨hu,hv,_,he,hsize⟩ := four_bounds x ⟨hi,hi'⟩ ⟨hj,hj'⟩ ha
  have hh : (second w : ℝ) ≤ phi (side d i) (side d j) x x nextLayer := by
    rw [side_phi d x h1 hlast hpar]
    rw [fullProd_eq_excessProd hm hl] at hS
    exact_mod_cast hS
  have h8 := (hh.trans (bound8 _ _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left hsize (by unfold mass; positivity))
  rw [← hs] at h8
  obtain ⟨ht,hk⟩ := remaining (hs.symm ▸ hw : 64 ≤ count (side d i) x + count (side d j) x)
    hpq hu hv he hloss h8
  exact four_three_inner x ⟨hi,hi'⟩ ⟨hj,hj'⟩ ha ht hk hd h1 hlast

theorem strictSecond : Goal285 := reduce_profile compress product_identity

end P285
