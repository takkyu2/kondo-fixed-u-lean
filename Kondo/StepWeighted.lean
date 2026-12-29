module

public import Kondo.StepInsert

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

def Lab.read (D : Fin n → Op V) :=
  trace (runTime z.core (z.dt n) D * z.S) / z.Z₀

theorem Lab.read_bound (hn : 0 < n) (he : Even n) {c : Fin n → ℝ}
    (hd : ∀ k, Cap (D k) (c k)) :
    |z.read D| ≤ z.mass * ∏ k, c k := by
  have hh : List.finRange n ≠ [] := by
    intro h
    simpa [hn.ne'] using congrArg List.length h
  obtain ⟨U,hu,heq⟩ := push_trace (X := z.trueStep (z.dt n))
    (List.nodup_finRange n) hh z.unit hd
  have hb := Gaps.weighted (l := List.finRange n) (z.symm_step (z.dt n)) U c
    (fun i _ => hu i) (by simpa using he)
  rw [List.length_finRange,z.step_pow hn,← List.prod_toFinset _ (List.nodup_finRange _),
    show (List.finRange n).toFinset = univ by ext i; simp,← turn_heat] at hb
  rw [← heq] at hb
  change |trace (runTime z.core (z.dt n) D * z.S)| ≤ _ * |z.Z| at hb
  rw [abs_of_pos z.Z_pos] at hb
  rw [read,abs_div,abs_of_pos z.Z₀_pos,mass,div_mul_eq_mul_div,mul_comm z.Z]
  exact div_le_div_of_nonneg_right hb z.Z₀_pos.le

theorem Lab.read_eq (hn : 0 < n) (D : Fin n → Op V) :
    z.read D = z.mass * gibbs z.core z.T false
      (backwards (fun i => Slab.motion z.core (D i) ((i.val:ℝ)*z.dt n)) (List.finRange n)
        * z.S) := by
  rw [read,mass,dt,thermal_line hn]
  change _ = z.Z / z.Z₀ * (_ / z.Z)
  field_simp [z.Z_pos.ne',z.Z₀_pos.ne']

end Chrono

end Reduction

end Kondo
