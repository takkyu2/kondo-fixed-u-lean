module

public import Kondo.BraggPass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ} {φ : ℕ → ℕ}
  {W : Site → Site → ℝ} {b : ℝ}

theorem bounds {ρ : Op (Cube m) →ₗ[ℝ] ℝ} (h : State ρ) : mass ρ ∈ Set.Icc (0:ℝ) (1/4) := by
  rw [mass,mass_total]
  constructor
  · apply div_nonneg _ (sq_nonneg _)
    rw [sum_comm]
    exact h.spin_form.2.2.2 (Cube m) id cubeColor
  have hu (i : Cube m) : |cubeColor i| = 1 := by
    nlinarith only [(cube_bip m).1 i,sq_abs (cubeColor i),sq (cubeColor i),abs_nonneg (cubeColor i)]
  have hx (i j : Cube m) : column ρ j i ≤ 1/4 := by
    apply (le_abs_self _).trans
    rw [column,abs_mul,abs_mul,hu,hu,one_mul,one_mul]
    exact h.zz_abs i j
  rw [div_le_iff₀ (sq_pos_of_pos (volume m))]
  apply (sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ => hx i j).trans
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Rows.limit (h : Rows ω) (hp : StrictMono φ) (hw : ∀ m, State (ω m))
    (hl : Local ω φ W) :
    ∃ b ∈ Set.Icc (0:ℝ) (1/4), Tendsto (fun n => mass (ω (φ n))) atTop (𝓝 b) ∧ Order W b := by
  have hc : CauchySeq (fun n => mass (ω (φ n))) := by
    apply scaled_cauchy
    intro ε he
    obtain ⟨N,hN⟩ := h.local_sample hp he
    obtain ⟨S,hS⟩ := Finset.exists_card_eq (α:=Site) (N+1)
    exact ⟨S.card,_,by rw [hS]; positivity,(hl.sum_limit hw 0 S).cauchySeq,hN S (by omega) 0⟩
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨b,isClosed_Icc.mem_of_tendsto hb (Eventually.of_forall (fun _ => bounds (hw _))),
    hb,h.far hp hw hl hb⟩

theorem extract (ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ) (hw : ∀ m, State (ω m)) :
    ∃ W φ, StrictMono φ ∧ Local ω φ W := by
  let x (m : ℕ) (i j : Site) := zz (ω m) (cubeMod m i) (cubeMod m j)
  have hc : IsCompact (Set.Icc (fun _ _ : Site => (-(1/4):ℝ)) (fun _ _ : Site => (1/4:ℝ))) :=
    isCompact_Icc
  have hp (m : ℕ) : x m ∈ Set.Icc (fun _ _ : Site => (-(1/4):ℝ)) (fun _ _ : Site => (1/4:ℝ)) :=
    ⟨fun _ _ => (abs_le.mp ((hw m).zz_abs _ _)).1,
      fun _ _ => (abs_le.mp ((hw m).zz_abs _ _)).2⟩
  obtain ⟨W,_,φ,hφ,hW⟩ := hc.tendsto_subseq hp
  exact ⟨W,φ,hφ,fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW i) j⟩

end Bragg

end Kondo
