module

public import Kondo.BreakClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

theorem denominator (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T)
    (E : Levels (oneBody J)) (w : V → ℝ) (g u a : ℝ) :
    Tendsto (fun n => val E w g u T a n (emptyPacket _)) atTop
      (𝓝 (mass o J g u T * gibbs (H o J g u) T false (twist w a))) := by
  simpa only [packet_empty,one_mul] using value_limit ho hj ht E w g u a (emptyPacket _)

theorem value_ne (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T)
    (E : Levels (oneBody J)) (hw : gibbs (H o J g u) T false (twist w a) ≠ 0) :
    ∀ᶠ n in atTop, val E w g u T a n (emptyPacket _) ≠ 0 :=
  (denominator ho hj ht E w g u a).eventually_ne (mul_ne_zero (mass_pos o hj g u T).ne' hw)

end Impulse

end Reduction

end Kondo
