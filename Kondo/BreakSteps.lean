module

public import Kondo.BreakProduct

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

theorem split (A B D : Op V) (dt : ℝ) (n : ℕ) :
    exp ((-((↑(n+1):ℝ)*dt)) • A) *
      (Slab.motion A D ((n:ℝ)*dt) * sequenceMat A B dt n) =
    exp ((-dt) • A) * D * (exp ((-dt) • A) * B)^n := by
  have he : exp ((-((↑(n+1):ℝ)*dt)) • A) * exp (((n:ℝ)*dt) • A) =
      exp ((-dt) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul,Nat.cast_succ,show -(((n:ℝ)+1)*dt)+(n:ℝ)*dt = -dt by ring]
  rw [Slab.motion,← time_product,← mul_assoc,← mul_assoc,← mul_assoc,he,mul_assoc]

def slices (o : V → ℕ) (J : V → V → ℝ) (w : V → ℝ) (g u T a : ℝ) (n : ℕ) :=
  let dt := rowStep T (n+1)
  exp ((-dt) • kinetic o J) * edge w g u a dt * Tied.matrixProduct o J w g u 0 dt n

open Kondo.Gas.Hub

def val (E : Levels (oneBody J)) (w : V → ℝ) (g u T a : ℝ) (n : ℕ) (U : V → Mono) :=
  Tied.records Prod.snd (ticks _ (n+1)) (rowStep T (n+1)) g u (spike w a n)
    (onGrid E T (n+1)) U []

end Impulse

end Reduction

end Kondo
