module

public import Kondo.PauliEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I : Type} {dt T u g s q δ : ℝ} {φ : X → ℝ} {L : List X}
  {F R K : Gas.Field X → Gas.Field X → ℝ}
  {O : X → Dir → VertexPoly X} {V : Gas.Field X → VertexPoly X}

theorem expand_slot (T : Gas.Field X → I) (C : I → I → ℝ)
    (h : ∀ i j, C j i = -C i j) (hL : Surface L) (dt g u : ℝ) (φ : X → ℝ)
    (x : X) (f : Obs X) (Y : List I) :
    expand T L dt g u φ C (used x f) Y =
      φ x * expand T L dt g u φ C (addAt x none f) Y +
      ∑ a, dt * angle g a * ∑ b, sg (axis a) b *
        expand T L dt g u φ C (addAt x (some a) f)
          (T (true,x,Gas.flip (axis a) b)::T (false,x,b)::Y) := by
  have he := (sourceData T dt g φ).used_build C h hL.1 x
  rw [ite_eq_left (hL.2 x)] at he
  have hh := DFunLike.congr_fun he f
  rw [LinearMap.comp_apply,Gas.Data.put_at] at hh
  have hs := (sourceData T dt g φ).skew_build C h L
  unfold expand
  rw [LinearMap.comp_apply,hh,map_sum]
  simp only [map_smul,product4_pair _ _ _ _ (hs _)]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    sourceData,Option.map,prependPair_at,prependPair_none,LinearMap.comp_apply,
    angle,mul_sum,mul_assoc]

variable [Fintype X]

abbrev SpinState (X : Type) := Gas.State X Mark (Gas.Field X)

def profile (L : List X) (dt g u : ℝ) (φ : X → ℝ) (F R K : Gas.Field X → Gas.Field X → ℝ) :
    SpinState X :=
  LinearMap.pi fun Y => (LinearMap.proj (Y.map Sum.inr)).comp
    (expand Sum.inl L dt g u φ (extend F R K id))

theorem profile_at (L : List X) (dt g u : ℝ) (φ : X → ℝ)
    (F R K : Gas.Field X → Gas.Field X → ℝ) (f : Obs X) :
    history (profile L dt g u φ F R K) f = unfoldWeight (seed L dt g u φ f) F R K id := by
  funext l Y
  exact (unfolded _ _ _ _ _ _ _ _ _ _ _ _).symm

end Reduction

end Kondo
