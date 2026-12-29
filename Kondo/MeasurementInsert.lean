module

public import Kondo.MeasurementTail
public import Kondo.DemandDrift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

open Choi Fold Sectors SpinSign

def spin_test (f : V → ℝ) (w : ℝ → ℝ) := diagonal (fun i => w (value f i))

theorem folded (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (f : V → ℝ) (w : ℝ → ℝ) :
    iso (Sectors.relabel o hp) (spin_test f w) =
      onDiag (fun s => w (OrderingField.source f s) • (1 : Duo (Bits V))) := by
  apply iso_eq
  intro v
  funext ⟨s,a,b⟩
  change wave o η (spin_test f w *ᵥ v) s a b =
    (_ *ᵥ unpackM (wave o η v)) (s,a,b)
  rw [onDiag_jump,jump_act,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  change _ = _ * wave o η v s a b
  simp only [spin_test,wave_entry,mulVec_diagonal,value,spinVal,unpack,basis_spin,OrderingField.source]
  ring

theorem preserve (o : V → ℕ) (hp : ∀ i, η i * η i = 1) (f : V → ℝ)
    {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) :
    Preserves (iso (Sectors.relabel o hp) (spin_test f w)) := by
  rw [folded]
  intro s t
  rw [block_diag]
  split
  · exact Choi.Good.one.scale (hw _)
  exact Choi.Good.zero

theorem conditioned (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (f : V → ℝ) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) :
    let X := spin_test f w
    let W := heat (H o J g u) T
    trace (W*X) ≤ (Fintype.card V+1:ℝ) * trace (W*X*selectQ V true) := by
  have hh := SpinSign.ratio ((SpinSign.thermal ho hj hp hg hu ht).mul (preserve o hp.1 f hw))
  rw [← canonical o hp.1,← map_mul,← map_mul,iso_trace,iso_trace] at hh
  exact hh

end Measurement

end Kondo
