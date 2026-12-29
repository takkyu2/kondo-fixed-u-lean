module

public import Kondo.BellThermal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bell

open Choi Fold Sectors SpinSign

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x a d : ℝ}

open Measurement

def scale (u T : ℝ) := 8*Real.sqrt (1+2*T/u)

theorem width [Nonempty V] (hu : 0 < u) (ht : 0 < T) :
    let n := (Fintype.card V:ℝ)
    let d := Real.sqrt (1+2*T/u)*Real.sqrt n
    1 ≤ d ∧ 1 ≤ u/(2*n*T)*d^2 := by
  intro n d
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast Fintype.card_pos (α := V)
  have hn' : 0 < n := by linarith
  have hp : 1 ≤ 1+2*T/u := le_add_of_nonneg_right (by positivity)
  have he : d^2 = (1+2*T/u)*n := by
    unfold d
    rw [mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt hn'.le]
  constructor
  · have h : 0 ≤ d := by unfold d; positivity
    nlinarith [one_le_mul_of_one_le_of_one_le hp hn]
  rw [he]
  field_simp
  linarith

theorem conditioned [Nonempty V] (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 < u) (ht : 0 < T)
    (f : V → ℝ) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) :
    let X := spin_test f w
    let W := heat (H o J g u) T
    trace (W*X) ≤ scale u T * Real.sqrt (Fintype.card V) * trace (W*X*selectQ V true) := by
  obtain ⟨hd,ha⟩ := width (V := V) hu ht
  have he : iso (Sectors.relabel o hp.1) (heat (rebate V u) T) =
      onDiag (fun _ => cutoff V (u/(2*Fintype.card V*T))) := by
    rw [cutoff_heat,split_iso,cutoff_entry]
    rfl
  have hh := ratio hd ha ((thermal ho hj hp hg hu.le ht).mul (preserve o hp.1 f hw))
  rw [← he,← canonical o hp.1,← map_mul,← map_mul,← map_mul,iso_trace,iso_trace] at hh
  have hc : Commute (heat (rebate V u) T) (spin_test f w) := by
    rw [cutoff_heat,toll,spin_test]
    show _ * _ = _ * _
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _ => mul_comm _ _)
  dsimp only
  rw [factor,Matrix.mul_assoc _ (heat (rebate V u) T),hc.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (heat (rebate V u) T),neutral,scale,mul_assoc 8]
  exact hh

end Bell

end Kondo
