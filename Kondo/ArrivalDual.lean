module

public import Kondo.ArrivalRead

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

variable {X V : Type} {π : X → V} {q s r g u dt T h b d e a M β : ℝ}
  {Z : VertexPoly X} {O : X → Dir → VertexPoly X} {z : Dir} {l : List (Token X)}
  {i j : V} {t : V → ℝ} {x : X} {c : Rates X V}

variable [Fintype X] {σ : Spins π} {S R B : Finset V} {f F : Obs X} {α p : Gas.Tag}
  {W : List (Gas.Field X)} {A : Bool → SpinState X} {ξ : Bool → X → ℝ} {y : Bool}
  {P : Finset V → Obs X → Gas.Tag → ℝ → Prop}

variable [Fintype V]

theorem SpinResponse.dual (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (hc : SpinCost π O dt g q s c)
    (hf : Gas.Good σ ∅ f) (h₀ : f (blank X Mark) = 1)
    (Λ : (List (Gas.Field X) → ℝ) →L[ℝ] ℝ)
    (hΛ : DualTest (fun y => history (A y) f []) (highPrice s) Λ) (y : Bool) :
    MarkTests (sitePair π c) q s (extendRead Λ.toLinearMap (history (A y) f)) :=
  (H.read Λ.toLinearMap).marks k hc (at_blank hf h₀ hΛ) hf y

theorem SpinResponse.test (H : SpinResponse π A O dt g b ξ)
    (k : SpinRates π O dt β g b q s) (hf : Gas.Good σ ∅ F) (h₀ : F (blank X Mark) = 1)
    (h : ∀ y W, |A y F W| ≤ (highPrice s)^W.length) (hg : Gas.Good σ S f) (y : Bool) :
    |A y f []| ≤ vol S := by
  have hh := H.bound k (e:=1) (at_blank hf h₀ (fun y W _ => h y W))
  simpa using hh y (W:=[]) hg (by simp)

end Reduction

end Kondo
