module

public import Kondo.NeelLaws
public import Kondo.FixedTransition

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CubicTail

open Bragg

variable {ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ} {φ : ℕ → ℕ}
  {W : Site → Site → ℝ} {b : ℝ} {g u T : ℝ}

def ordered (p : ℝ → ℝ) := {t | 0 < t ∧ 0 < p t}

def endpoint (p : ℝ → ℝ) := sSup (ordered p)

set_option exponentiation.threshold 1024

variable (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)

include hg hl hu hu'

theorem inclusion : ordered (lower g u) ⊆ ordered (upper g u) ∧
    ordered (upper g u) ⊆ ordered (cubeMagnetization g u) := by
  refine ⟨fun t ht => ⟨ht.1,ht.2.trans_le (laws hg hl hu hu' ht.1).2.1⟩,?_⟩
  intro t ht
  have hm := (Tiling.interval hg.le hu ht.1).1
  refine ⟨ht.1,hm.lt_of_ne ?_⟩
  intro he
  have hh := (laws hg hl hu hu' ht.1).2.2.1
  rw [← he] at hh
  linarith only [ht.2,hh]

theorem chain : g^2/160 ≤ endpoint (lower g u) ∧
    endpoint (lower g u) ≤ endpoint (upper g u) ∧ endpoint (upper g u) ≤ cubeTc g u := by
  have ha : 0 < g^2/160 := by positivity
  have hx : g^2/160 ∈ ordered (lower g u) := ⟨ha,lt_of_lt_of_le (by norm_num)
    ((laws hg hl hu hu' ha).2.2.2 le_rfl)⟩
  obtain ⟨hl',hu₁⟩ := inclusion hg hl hu hu'
  have hb : BddAbove (ordered (cubeMagnetization g u)) := by
    refine ⟨2^59*g^2,fun t ht => le_of_not_gt fun h => ht.2.ne' ?_⟩
    exact (cube_fixed_u_window u hu hu' g ⟨hg,hl⟩).2.2.1 t h.le
  have hh := hb.mono hu₁
  exact ⟨le_csSup (hh.mono hl') hx,csSup_le_csSup hh (Set.nonempty_of_mem hx) hl',
    csSup_le_csSup hb (Set.nonempty_of_mem (hl' hx)) hu₁⟩

end CubicTail

end Kondo
