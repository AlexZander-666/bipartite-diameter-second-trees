import Classes
import Realize
import Reduction
open SimpleGraph
namespace P285

/-- The three remaining interfaces use the original spanning tree count. -/
def FullClass (d w : ℕ) : Prop :=
  ∀ f : Fin (d+1+w) → ℕ, (∀ x, 1 ≤ f x ∧ f x ≤ d+1) →
    {x | f x = 1}.ncard = 1 →
    (∀ k, 1 ≤ k → k ≤ d+1 → ∃ x, f x = k) →
    second w ≤ tau (layerGraph f) →
    (tau (layerGraph f) = first w ∧ patternAt d w (layerGraph f) false) ∨
    (tau (layerGraph f) = second w ∧ patternAt d w (layerGraph f) true)

def TemplateCount (d w : ℕ) : Prop :=
  ∀ (G : Graph d w) (b : Bool), patternAt d w G b →
    tau G = if b then second w else first w

def Loss (d w : ℕ) : Prop :=
  ∀ G : Graph d w, patternAt d w G false → ∀ e ∈ G.edgeSet,
    first w ≤ (w+5)*(first w - tau (G.deleteEdges {e}))

theorem reduce285
    (cover : ∀ d w, 4 ≤ d → 64 ≤ w → FullClass d w)
    (value : ∀ d w, 4 ≤ d → 64 ≤ w → TemplateCount d w)
    (loss : ∀ d w, 4 ≤ d → 64 ≤ w → Loss d w) :
    Goal285 := by
  intro d w hd hw
  refine ⟨gap w, exists_template_graph hd hw, ?_, fun _ _ _ _ ↦ class_iff hd hw⟩
  intro G hG
  have high (h : second w ≤ tau G) :
      (tau G = first w ∧ patternAt d w G false) ∨
      (tau G = second w ∧ patternAt d w G true) := by
    obtain ⟨f,hr,h1,hn,hle,hall⟩ := exists_layers hG
    have cl := cover d w hd hw f hr h1 hn (le_trans h (tau_mono hle))
    have hJ := (hall _ hle le_rfl).1
    have he : G = layerGraph f := by
      apply saturation hw hle hJ h
      · exact cl.imp And.left (fun h ↦ le_of_eq h.1)
      · intro hm
        rcases cl with ⟨_,hp⟩|⟨hs,_⟩
        · exact loss d w hd hw _ hp
        · exact False.elim ((gap w).ne (hs.symm.trans hm))
    rw [he]
    exact cl
  have hg := gap w
  refine ⟨?_, ⟨?_,value d w hd hw G false⟩, ?_, ⟨?_,value d w hd hw G true⟩⟩
  · by_cases h : second w ≤ tau G
    · rcases high h with h|h <;> omega
    · omega
  · intro h
    rcases high (by omega) with h'|h'
    · exact h'.2
    · omega
  · intro h
    by_cases hl : second w ≤ tau G
    · rcases high hl with h'|h' <;> omega
    · omega
  · intro h
    rcases high h.ge with h'|h'
    · omega
    · exact h'.2
end P285
