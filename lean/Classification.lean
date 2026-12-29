import Exchange
import Profile

/-! Reduction to the layer-product identity and the compression of singleton-ended profiles. -/

namespace P285

def Compression285 : Prop :=
  ∀ d w, 4 ≤ d → 64 ≤ w → ∀ m : ℕ → ℕ, ValidProfile d w m → m (d+1) = 1 →
    second w ≤ fullProd d m → ∃ i, 3 ≤ i ∧ i < d ∧ InThree d i (fun j ↦ m j - 1)

def Product285 : Prop :=
  ∀ d w, 4 ≤ d → 64 ≤ w → ∀ f : Fin (d+1+w) → ℕ, (∀ z, 1 ≤ f z ∧ f z ≤ d+1) →
    {z | f z = 1}.ncard = 1 → (∀ j, 1 ≤ j → j ≤ d+1 → ∃ z, f z = j) →
    tau (layerGraph f) = fullProd d (layerSize f)

variable {d w i : ℕ} {m : ℕ → ℕ} {r : Bool}

/-- Allow either orientation of a template in the given distance labeling. -/
def FitsProfile (d w i : ℕ) (m : ℕ → ℕ) (r : Bool) : Prop :=
  (∀ j, 1 ≤ j → j ≤ d+1 → m j = sizes w i j r) ∨
  (∀ j, 1 ≤ j → j ≤ d+1 → m (d+2-j) = sizes w (d+2-i) j r)

private theorem fits_of_wings (hi : 3 ≤ i) (hj : i < d)
    (h0 : ∀ j, 1 ≤ j → j ≤ d+1 → j ≠ i-1 → j ≠ i → j ≠ i+1 → m j = 1)
    (hb : m i = Y w + 1)
    (hwing :
      (m (i-1) = (if r then u w else u w+1) ∧ m (i+1) = (if r then v w+2 else v w+1)) ∨
      (m (i+1) = (if r then u w else u w+1) ∧ m (i-1) = (if r then v w+2 else v w+1))) :
    FitsProfile d w i m r := by
  rcases hwing with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    intro j h1 hu
    unfold sizes
    split
    · rw [show j = i-1 by omega, hl]
    split
    · rw [show j = i by omega, hb]
    split
    · rw [show j = i+1 by omega, hr]
    exact h0 j h1 hu (by omega) (by omega) (by omega)
  · right
    intro j h1 hu
    unfold sizes
    split
    · rw [show d+2-j = i+1 by omega, hl]
    split
    · rw [show d+2-j = i by omega, hb]
    split
    · rw [show d+2-j = i-1 by omega, hr]
    exact h0 _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem classify_singleton (hc : Compression285) (hd : 4 ≤ d) (hw : 64 ≤ w)
    (hm : ValidProfile d w m) (hl : m (d+1) = 1) (hs : second w ≤ fullProd d m) :
    ∃ i, 3 ≤ i ∧ i < d ∧
      ((fullProd d m = first w ∧ FitsProfile d w i m false) ∨
       (fullProd d m = second w ∧ FitsProfile d w i m true)) := by
  obtain ⟨i, hi, hj, ht⟩ := hc d w hd hw m hm hl hs
  have hwings : m (i-1) - 1 + (m (i+1) - 1) = X w := by
    by_contra hne
    exact hs.not_gt (fullProd_three_lt hm hl hw hi hj ht hne)
  have hsumm := (sum_three (by omega) hj.le ht).symm.trans hm.excess_sum
  have hxy : X w + Y w = w := by unfold X Y; omega
  have ha := hm.2.1 (i-1) (by omega) (by omega)
  have hb : m i = Y w + 1 := by
    have := hm.2.1 i (by omega) (by omega)
    omega
  have hz := hm.2.1 (i+1) (by omega) (by omega)
  have h0 : ∀ j, 1 ≤ j → j ≤ d+1 → j ≠ i-1 → j ≠ i → j ≠ i+1 → m j = 1 := by
    intro j h1 hu h2 h3 h4
    have hval : m j - 1 = 0 := ht j (Finset.mem_Icc.mpr ⟨h1, hu⟩) h2 h3 h4
    have := hm.2.1 j h1 hu
    omega
  have he : fullProd d m = ((m (i-1) - 1) + 1) * ((m (i+1) - 1) + 1) * D w := by
    rw [fullProd_three hm hl hi hj ht (Nat.sub_add_cancel ha).symm hb
      (Nat.sub_add_cancel hz).symm, hwings, D]
    ac_rfl
  have hu : 1 ≤ u w := by unfold u X; omega
  refine ⟨i, hi, hj, ?_⟩
  rcases (fixed_support hw hwings).mp (hs.trans he.le) with h | h
  · left
    refine ⟨?_, fits_of_wings hi hj h0 hb ?_⟩
    · rw [he, first]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      ac_rfl
    · simp only [Bool.false_eq_true, if_false]
      omega
  · right
    refine ⟨?_, fits_of_wings hi hj h0 hb ?_⟩
    · rw [he, second]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, Nat.sub_add_cancel hu]
      ac_rfl
    · simp only [if_true]
      omega

theorem max_singleton (hc : Compression285) (hd : 4 ≤ d) (hw : 64 ≤ w)
    (hm : ValidProfile d w m) (hl : m (d+1) = 1) : fullProd d m ≤ first w := by
  by_cases hs : second w ≤ fullProd d m
  · obtain ⟨_, _, _, (⟨h, _⟩ | ⟨h, _⟩)⟩ := classify_singleton hc hd hw hm hl hs
    · exact h.le
    · exact h.le.trans (gap w).le
  · exact (le_of_not_ge hs).trans (gap w).le

theorem singleton_of_high (hc : Compression285) (hd : 4 ≤ d) (hw : 64 ≤ w)
    (hm : ValidProfile d w m) (hs : second w ≤ fullProd d m) : m (d+1) = 1 := by
  have h1 := hm.2.1 (d+1) (by omega) le_rfl
  by_contra hn
  have he := fullProd_append_ge (by omega : 1 ≤ d) (show 2 ≤ m (d+1) by omega)
  have hu := max_singleton hc (by omega : 4 ≤ d+1) hw hm.append appendLayer_last
  exact hs.not_gt (end_excludes hw (he.trans hu))

theorem pattern_of_fit {f : Fin (d+1+w) → ℕ} (hr : ∀ z, 1 ≤ f z ∧ f z ≤ d+1)
    (hi : 3 ≤ i) (hj : i < d) (h : FitsProfile d w i (layerSize f) r) :
    patternAt d w (layerGraph f) r := by
  rcases h with h | h
  · exact ⟨i, hi, hj, f, hr, h, fun _ _ ↦ Iff.rfl⟩
  · let g := fun z ↦ d+2-f z
    refine ⟨d+2-i, by omega, by omega, g, ?_, ?_, ?_⟩
    · intro z
      have := hr z
      unfold g
      omega
    · intro j h1 hu
      have he : {z | g z = j} = {z | f z = d+2-j} := by
        ext z
        change d+2-f z = j ↔ f z = d+2-j
        have := hr z
        omega
      rw [he]
      exact h j h1 hu
    · intro z t
      have := hr z
      have := hr t
      rw [layerGraph_adj]
      unfold g
      omega

theorem fullClass_of_profile (hc : Compression285) (hp : Product285)
    (hd : 4 ≤ d) (hw : 64 ≤ w) : FullClass d w := by
  intro f hr h1 hn hs
  have he := hp d w hd hw f hr h1 hn
  rw [he] at hs ⊢
  have hm := validProfile_of_labels hr h1 hn
  have hl := singleton_of_high hc hd hw hm hs
  obtain ⟨i, hi, hj, (⟨ht, hf⟩ | ⟨ht, hf⟩)⟩ := classify_singleton hc hd hw hm hl hs
  · exact Or.inl ⟨ht, pattern_of_fit hr hi hj hf⟩
  · exact Or.inr ⟨ht, pattern_of_fit hr hi hj hf⟩

theorem templateCount_of_product (hp : Product285) (hd : 4 ≤ d) (hw : 64 ≤ w) :
    TemplateCount d w := by
  rintro G b ⟨i, hi, hj, f, hr, hm, he⟩
  have h1 : {z | f z = 1}.ncard = 1 := by
    rw [hm 1 le_rfl (by omega)]
    unfold sizes
    split_ifs <;> omega
  have hG : G = layerGraph f := by
    ext x y
    exact he x y
  rw [hG, hp d w hd hw f hr h1 (occupied hw hm)]
  exact fullProd_template_labels hw hi hj b hr hm

theorem reduce_profile (hc : Compression285) (hp : Product285) : Goal285 :=
  reduce_two (fun _ _ hd hw ↦ fullClass_of_profile hc hp hd hw)
    (fun _ _ hd hw ↦ templateCount_of_product hp hd hw)

end P285
