module

public import Kondo.ThermalCorner

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

/-- The positive part of a thermal frontier can have several components.
Its first point is the infimum of all positive zeros. The last one is
the supremum of all positive ordered temperatures. -/
theorem thermal_frontier {a b : ℝ} {p : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn : ∀ t, 0 < t → 0 ≤ p t)
    (hl : ∀ t, 0 < t → t ≤ a → 0 < p t) (hh : ∀ t, b ≤ t → p t = 0) :
    let O := {t : ℝ | 0 < t ∧ 0 < p t}
    let Z := {t : ℝ | 0 < t ∧ p t = 0}
    let B := {t : ℝ | 0 < t ∧ t ∈ frontier O}
    B ⊆ Set.Icc a b ∧ IsCompact B ∧ IsLeast B (sInf Z) ∧ IsGreatest B (sSup O) ∧
      (∀ t, 0 < t → t < sInf Z → 0 < p t) ∧ (∀ t, sSup O < t → p t = 0) := by
  intro O Z B
  have hO : a ∈ O := ⟨ha,hl _ ha le_rfl⟩
  have hZ : b ∈ Z := ⟨hb,hh _ le_rfl⟩
  have h₁ : a ∈ lowerBounds Z := fun t ht =>
    le_of_not_gt (fun h => (hl t ht.1 h.le).ne' ht.2)
  have h₂ : b ∈ upperBounds O := fun t ht =>
    le_of_not_gt (fun h => ht.2.ne' (hh t h.le))
  have hi := le_csInf (s:=Z) ⟨_,hZ⟩ (fun _ ht => h₁ ht)
  have hs := csSup_le (s:=O) ⟨_,hO⟩ (fun _ ht => h₂ ht)
  have hp := ha.trans_le hi
  have hq := ha.trans_le (le_csSup ⟨_,h₂⟩ hO)
  have ho : Set.Ioo 0 (sInf Z) ⊆ O := by
    intro t ht
    refine ⟨ht.1,lt_of_le_of_ne (hn t ht.1) ?_⟩
    exact fun he => ht.2.not_ge (csInf_le ⟨_,h₁⟩ (show t ∈ Z from ⟨ht.1,he.symm⟩))
  have hno : Set.Ioi (sSup O) ⊆ Oᶜ := fun _ ht he => not_lt_of_ge (le_csSup ⟨_,h₂⟩ he) ht
  have hm : IsLeast B (sInf Z) := by
    refine ⟨⟨hp,?_⟩,?_⟩
    · rw [frontier_eq_closure_inter_closure]
      refine ⟨closure_mono ho ?_,?_⟩
      · rw [closure_Ioo hp.ne]
        exact ⟨hp.le,le_rfl⟩
      have hx : Z ⊆ Oᶜ := fun _ hz he => he.2.ne' hz.2
      exact closure_mono hx (csInf_mem_closure ⟨_,hZ⟩ ⟨_,h₁⟩)
    intro t ht
    exact le_of_not_gt fun hx => ht.2.2 (interior_maximal ho isOpen_Ioo ⟨ht.1,hx⟩)
  have hM : IsGreatest B (sSup O) := by
    refine ⟨⟨hq,?_⟩,?_⟩
    · rw [frontier_eq_closure_inter_closure]
      refine ⟨csSup_mem_closure ⟨_,hO⟩ ⟨_,h₂⟩,closure_mono hno ?_⟩
      rw [closure_Ioi]
      exact le_rfl
    intro t ht
    have hx : O ⊆ Set.Iic (sSup O) := fun _ he => le_csSup ⟨_,h₂⟩ he
    exact closure_minimal hx isClosed_Iic ht.2.1
  have hw : B ⊆ Set.Icc a b := fun _ ht =>
    ⟨hi.trans (hm.2 ht),(hM.2 ht).trans hs⟩
  refine ⟨hw,?_,hm,hM,fun _ ht hc => (ho ⟨ht,hc⟩).2,?_⟩
  · have he : B = Set.Icc a b ∩ frontier O := Set.Subset.antisymm
      (fun _ ht => ⟨hw ht,ht.2⟩) (fun _ ht => ⟨ha.trans_le ht.1.1,ht.2⟩)
    rw [he]
    exact isCompact_Icc.inter_right isClosed_frontier
  intro t ht
  have hz := hn t (hq.trans ht)
  exact le_antisymm (le_of_not_gt fun hx => hno ht ⟨hq.trans ht,hx⟩) hz

end Tiling

end Kondo
