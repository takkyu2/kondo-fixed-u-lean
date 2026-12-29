module

public import Kondo.EstuaryLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

open DOS
variable {η : V → ℝ}

theorem free_action (E : Levels (oneBody J)) (s : ℝ) (k : V) :
    freeA J s *ᵥ columnC E.U k = poleDen s (E.e k) • columnC E.U k := by
  change ((Complex.I*s) • (1:Matrix V V ℂ) + hopping J) *ᵥ columnC E.U k = _
  rw [add_mulVec,smul_mulVec,one_mulVec,columnC_eigen (to_free E),← add_smul,poleDen,
    sub_eq_add_neg]

theorem column_inverse (E : Levels (oneBody J)) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (k : V) :
    freeR J s *ᵥ columnC E.U k = (poleDen s (E.e k))⁻¹ • columnC E.U k := by
  have hh := congrArg (fun x => freeR J s *ᵥ x) (free_action E s k)
  rw [mulVec_mulVec,free_left hj hs,one_mulVec,Matrix.mulVec_smul] at hh
  conv_rhs => rw [hh,inv_smul_smul₀ (pole_ne hs _)]

end Chrono

end Reduction

end Kondo
