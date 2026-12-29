module

public import Kondo.BreakField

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

def kick (w : V → ℝ) (g u a dt : ℝ) (i : V) :=
  Tied.onsite (dt*u) i + ((a*w i) • (Tied.onsite (dt*u) i * atSite i locZ) +
    (-(dt*g)) • atSite i exchange)

def edge (w : V → ℝ) (g u a dt : ℝ) :=
  backwards (kick w g u a dt) (siteList V)

def twist (w : V → ℝ) (a : ℝ) :=
  backwards (fun i => 1 + (a*w i) • atSite i locZ) (siteList V)

theorem edge_zero (w : V → ℝ) (g u a : ℝ) :
    edge w g u a 0 = twist w a := by
  unfold edge twist
  refine congrArg (fun D => backwards D (siteList V)) ?_
  funext i
  simp [kick]

theorem edge_eq (w : V → ℝ) (g u a : ℝ) (hd : 0 < dt) :
    edge w g u a dt = Tied.piece w g u (a/dt) dt := by
  unfold edge Tied.piece
  refine congrArg (fun D => backwards D (siteList V)) ?_
  funext i
  simp only [kick,Tied.factor,mul_div_cancel₀ a hd.ne']

theorem edge_cont (w : V → ℝ) (g u a : ℝ) :
    Continuous (edge w g u a) := by
  unfold edge
  generalize siteList V = L
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    simp only [backwards_cons]
    refine ih.mul ?_
    unfold kick Tied.onsite
    fun_prop

end Impulse

end Reduction

end Kondo
