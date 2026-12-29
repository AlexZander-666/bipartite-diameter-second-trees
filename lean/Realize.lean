import Layers

/-! Realizing arbitrary layer counts and the two extremal templates. -/

namespace P285
variable {d w i : ℕ}

/-- Realize a list of layer sizes on a fixed finite vertex set. -/
theorem exists_layer_labels {n : ℕ} (m : ℕ → ℕ)
    (hs : (∑ k : Fin (d+1), m (k.val+1)) = n) :
    ∃ f : Fin n → ℕ, (∀ x, 1 ≤ f x ∧ f x ≤ d+1) ∧
      (∀ j, 1 ≤ j → j ≤ d+1 → {x | f x = j}.ncard = m j) := by
  let e : Fin n ≃ (Σ k : Fin (d+1), Fin (m (k.val+1))) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hs])
  let f : Fin n → ℕ := fun x ↦ (e x).1.val + 1
  refine ⟨f, fun x ↦ ⟨Nat.succ_pos _, (e x).1.isLt⟩, ?_⟩
  intro j hj hu
  let a : Fin (d+1) := ⟨j-1, by omega⟩
  have ha : a.val + 1 = j := by dsimp [a]; omega
  have hh : (Set.univ : Set (Fin (m (a.val+1)))).ncard = {x | f x = j}.ncard := by
    apply Set.ncard_congr (fun t _ ↦ e.symm ⟨a, t⟩)
    · intro t _
      simp [f, ha]
    · intro x y _ _ he
      simpa using e.symm.injective he
    · intro x hx
      change (e x).1.val + 1 = j at hx
      generalize he : e x = p at hx
      obtain ⟨k, t⟩ := p
      have hk : k = a := Fin.ext (Nat.add_right_cancel (hx.trans ha.symm))
      subst k
      exact ⟨t, Set.mem_univ _, by rw [← he, e.symm_apply_apply]⟩
  simpa [Set.ncard_univ, ha] using hh.symm

theorem template_positive (hw : 64 ≤ w) (j : ℕ) (b : Bool) : 0 < sizes w i j b := by
  unfold sizes u X
  split_ifs <;> omega

theorem template_total (hw : 64 ≤ w) (hi : 3 ≤ i) (hj : i < d) (b : Bool) :
    (∑ k : Fin (d+1), sizes w i (k.val+1) b) = d+1+w := by
  let l : Fin (d+1) := ⟨i-2, by omega⟩
  let c : Fin (d+1) := ⟨i-1, by omega⟩
  let r : Fin (d+1) := ⟨i, by omega⟩
  let a := if b then u w - 1 else u w
  let z := if b then v w + 1 else v w
  have ha : 1 ≤ u w := by unfold u X; omega
  have he (k : Fin (d+1)) : sizes w i (k.val+1) b =
      1 + (if k = l then a else 0) + (if k = c then Y w else 0) +
        (if k = r then z else 0) := by
    have hl : k.val + 1 + 1 = i ↔ k = l := by simp [Fin.ext_iff, l]; omega
    have hc : k.val + 1 = i ↔ k = c := by simp [Fin.ext_iff, c]; omega
    have hr : k.val + 1 = i + 1 ↔ k = r := by simp [Fin.ext_iff, r]
    unfold sizes a z
    simp only [hl, hc, hr]
    split_ifs <;> omega
  simp only [he, Finset.sum_add_distrib]
  have hw' : a + Y w + z = w := by
    dsimp [a, z, u, v, X, Y]
    split_ifs <;> omega
  simp [Finset.sum_ite_eq']
  omega

theorem exists_template_graph (hd : 4 ≤ d) (hw : 64 ≤ w) (b : Bool) (i : ℕ)
    (hi : 3 ≤ i) (hj : i < d) :
    ∃ G : Graph d w, admissible G d ∧ realizes G d w i b := by
  obtain ⟨f, hr, hm⟩ := exists_layer_labels (d := d) (fun j ↦ sizes w i j b)
    (template_total hw hi hj b)
  refine ⟨layerGraph f, layerGraph_admissible (by omega) hr ?_, f, hr, hm, fun _ _ ↦ Iff.rfl⟩
  intro j h₁ h₂
  have hp : 0 < {x | f x = j}.ncard := (hm j h₁ h₂).symm ▸ template_positive (i := i) hw j b
  exact (Set.ncard_pos (Set.toFinite _)).mp hp

end P285
