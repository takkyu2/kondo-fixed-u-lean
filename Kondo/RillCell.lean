module

public import Kondo.RillLimit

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

open Kondo.Gas

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

variable {E : Levels (oneBody J)} (z : Lab V) {x y : V} {l : Fin n}

open MeasureTheory

def Lab.each (x y i : V) := ∫ t in (0:ℝ)..1/z.T, z.response x y i t

def Lab.induced (x y : V) := ∑ i, z.each x y i

theorem Lab.each_limit (x y i : V) :
    Tendsto (fun n => z.dt n * ∑ k, z.sample x y i n k) atTop
      (𝓝 ((-2*z.mass)*z.each x y i)) := by
  obtain ⟨a,ha,hG⟩ := z.sample_bounded x y i
  have hc : Continuous (fun t => z.form x y i (t,0,0)) :=
    (z.form_cont x y i).comp (by fun_prop : Continuous (fun t : ℝ => (t,(0:ℝ),(0:ℝ))))
  have hh : CloseSamples (z.sample x y i) z.T (fun t => z.form x y i (t,0,0)) :=
    fun _ he => z.profile x y i he
  have he := sample_limit hh z.temp hc ha.le hG
  simp only [z.form_at,intervalIntegral.integral_const_mul] at he
  exact he

theorem Lab.trace_limit (x y : V) :
    Tendsto (z.traceLine x y) atTop (𝓝 ((-2*z.mass)*z.induced x y)) := by
  have hh := tendsto_finsetSum univ (fun i _ => z.each_limit x y i)
  simp only [← Finset.mul_sum] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  rw [traceLine,sum_comm]

end Chrono

end Reduction

end Kondo
