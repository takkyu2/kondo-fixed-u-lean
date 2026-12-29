module

public import Kondo.PortWindow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

open Tiling OrderingField

variable {m : ℕ} {g u T h s : ℝ} {c : Bool}

set_option exponentiation.threshold 650

/-- Select the last level crossing without assuming monotonicity in temperature. -/
theorem last_crossing {f : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (ha : r < f a)
    (hb : ∀ t, b ≤ t → f t < r) :
    ∃ t ∈ Set.Ioo a b, f t = r ∧ ∀ x, t < x → f x < r := by
  let S := Set.Icc a b ∩ f ⁻¹' {r}
  have hs : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset hs Set.inter_subset_left
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hab.le hf
    (show r ∈ Set.Icc (f b) (f a) from ⟨(hb _ le_rfl).le,ha.le⟩)
  obtain ⟨t,ht,hm⟩ := hc.exists_isMaxOn (show S.Nonempty from ⟨v,hv,he⟩)
    (continuousOn_id (s:=S))
  have he' : f t = r := ht.2
  have h₁ : a < t := lt_of_le_of_ne ht.1.1 (fun e => ha.ne (e ▸ he'.symm))
  have h₂ : t < b := lt_of_not_ge (fun h => (hb t h).ne he')
  refine ⟨t,⟨h₁,h₂⟩,he',?_⟩
  intro x hx
  by_cases hy : b ≤ x
  · exact hb _ hy
  by_contra! h
  have hsub : Set.Icc x b ⊆ Set.Icc a b := Set.Icc_subset_Icc (h₁.trans hx).le le_rfl
  obtain ⟨y,hy',he''⟩ := intermediate_value_Icc' (le_of_not_ge hy) (hf.mono hsub)
    (show r ∈ Set.Icc (f b) (f x) from ⟨(hb _ le_rfl).le,h⟩)
  have hyt : y ≤ t := hm (show y ∈ S from ⟨hsub hy',he''⟩)
  exact hx.not_ge (hy'.1.trans hyt)

end SectorField

end Reduction

end Kondo
