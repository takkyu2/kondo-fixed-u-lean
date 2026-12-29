module

public import Kondo.FixedAmplitude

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

def tails (ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ) :=
  {b | ∃ φ W, StrictMono φ ∧ Local ω φ W ∧ Order W b}

def sequence (ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ) (m : ℕ) := Bragg.mass (ω m)

theorem sample (h : Rows ω) (hw : ∀ m, State (ω m)) (hp : Tendsto φ atTop atTop)
    (hb : Tendsto (sequence ω ∘ φ) atTop (𝓝 b)) : b ∈ tails ω := by
  obtain ⟨ψ,hψ,hp'⟩ := strictMono_subseq_of_tendsto_atTop hp
  let x (n : ℕ) (i j : Site) := zz (ω (φ (ψ n))) (cubeMod (φ (ψ n)) i) (cubeMod (φ (ψ n)) j)
  have hc : IsCompact (Set.Icc (fun _ _ : Site => (-(1/4):ℝ)) (fun _ _ : Site => (1/4:ℝ))) :=
    isCompact_Icc
  have hx (n : ℕ) : x n ∈ Set.Icc (fun _ _ : Site => (-(1/4):ℝ)) (fun _ _ : Site => (1/4:ℝ)) :=
    ⟨fun _ _ => (abs_le.mp ((hw _).zz_abs _ _)).1,
      fun _ _ => (abs_le.mp ((hw _).zz_abs _ _)).2⟩
  obtain ⟨W,_,θ,hθ,hW⟩ := hc.tendsto_subseq hx
  have hl : Local ω ((φ ∘ ψ) ∘ θ) W :=
    fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW i) j
  exact ⟨_,W,hp'.comp hθ,hl,h.far (hp'.comp hθ) hw hl
    (hb.comp (hψ.comp hθ).tendsto_atTop)⟩

theorem converges (h : Rows ω) (hw : ∀ m, State (ω m))
    (hb : b ∈ tails ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (sequence ω ∘ φ) atTop (𝓝 b) := by
  obtain ⟨φ,W,hp,hl,hd⟩ := hb
  obtain ⟨a,_,ha,ho⟩ := h.limit hp hw hl
  have he := tendsto_nhds_unique (ho 0) (hd 0)
  exact ⟨φ,hp,he ▸ (show Tendsto (sequence ω ∘ φ) atTop (𝓝 a) from ha)⟩

end CubicTail

end Kondo
