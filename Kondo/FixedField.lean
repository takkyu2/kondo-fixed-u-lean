module

public import Kondo.PortSequence
public import Kondo.FixedEdge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Reduction.Chrono

set_option exponentiation.threshold 2048

/-- One and the same weak field distinguishes the two thermal regimes in
each large box. The last crossing here concerns a finite-volume observable. -/
theorem cube_fixed_u_field (m : ℕ) (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (hm : 10^64 ≤ m) (hm' : 2*10^21 ≤ (m:ℝ)*g) :
    let L := ((4*m+6:ℕ):ℝ)
    let N := (Fintype.card (Cube m):ℝ)
    let A := H (ordering _) (cubeJ m) g u
    2^12*g^2/L^2 ≤ g^2/L ∧ 128/L < 0.0001 ∧
    (∀ T : ℝ, 0 < T → T ≤ g^2/160 →
      0.0004 ≤ gibbs A T false (M cubeColor * M cubeColor) / N^2) ∧
    ∀ (c : Bool) (h : ℝ), h ∈ Set.Icc (2^12*g^2/L^2) (g^2/L) →
      let r := fun T => gibbs (A - h • M cubeColor) T c (M cubeColor)/N
      (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ r T) ∧
      (∀ T : ℝ, 2^59*g^2 ≤ T → r T ∈ Set.Icc 0 (128/L)) ∧
      ∀ a : ℝ, a ∈ Set.Ioo (128/L) 0.00012 →
        ∃ t ∈ Set.Ioo (g^2/160) (2^59*g^2), r t = a ∧ ∀ T, t < T → r T < a := by
  intro L N A
  have d : Reduction.SectorField.Large m g := ⟨hm,hm'⟩
  refine ⟨d.range hg,d.separate,fun _ ht hT => d.square hg hl hu hu' ht hT,?_⟩
  intro c h hh r
  have hh₀ : 0 ≤ h := le_trans (by unfold L;positivity) hh.1
  exact ⟨fun _ ht hT => d.ordered hg hl hu hu' ht hT hh.1 c,
    fun _ hc => d.high hg hl hu hu' hc hh₀ hh.2 c,
    fun _ ha => d.crossing hg hl hu hu' hh.1 hh.2 c ha⟩

end Kondo
