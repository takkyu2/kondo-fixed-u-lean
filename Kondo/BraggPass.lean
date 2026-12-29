module

public import Kondo.BraggBoundary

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

theorem Rows.local_sample (h : Rows ω) (hp : StrictMono φ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset Site, N ≤ S.card → ∀ i : Site, ∀ᶠ n in atTop,
      |(∑ j ∈ S, column (ω (φ n)) (cubeMod (φ n) i) (cubeMod (φ n) j)) -
        S.card*mass (ω (φ n))| ≤ ε*S.card := by
  obtain ⟨N,hN⟩ := h ε he
  refine ⟨N,fun S hS i => ?_⟩
  filter_upwards [hp.tendsto_atTop.eventually
    (eventually_injective cube_separates S)] with n hn
  have hx := hN (φ n) (S.image (cubeMod (φ n))) ((card_image_of_injOn hn).symm ▸ hS)
    (cubeMod (φ n) i)
  rwa [card_image_of_injOn hn,sum_image hn] at hx

theorem Rows.far (h : Rows ω) (hp : StrictMono φ) (hw : ∀ m, State (ω m))
    (hl : Local ω φ W) (hb : Tendsto (fun n => mass (ω (φ n))) atTop (𝓝 b)) : Order W b := by
  intro i
  apply cofinite_limit
  intro ε he
  obtain ⟨N,hN⟩ := h.local_sample hp he
  refine ⟨N,fun S hs => ?_⟩
  exact le_of_tendsto ((hl.sum_limit hw i S).sub (hb.const_mul (S.card:ℝ))).abs (hN S hs i)

theorem scaled_cauchy {f : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ (r : ℝ) (x : ℕ → ℝ), 0 < r ∧ CauchySeq x ∧
      ∀ᶠ n in atTop, |x n - r*f n| ≤ ε*r) : CauchySeq f := by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨r,x,hr,hx,ha⟩ := h (ε/3) (by positivity)
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hx (ε*r/3) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  refine ⟨max M N,fun m hm n hn => ?_⟩
  have h₁ := abs_le.mp (hN m (by omega))
  have h₂ := abs_le.mp (hN n (by omega))
  have h₃ := hM m (by omega) n (by omega)
  rw [Real.dist_eq,abs_lt] at h₃ ⊢
  constructor <;> apply (mul_lt_mul_iff_right₀ hr).mp <;>
    linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end Bragg

end Kondo
