module

public import Kondo.BraggResidual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

variable {P δ ε R : ℝ}

/-- Parameters for recovering a localized spin from two consecutive
slab widths. They do not involve the torus or a lower bound on T. -/
structure Plan (g R ε P δ d : ℝ) : Prop where
  spin : 0 < g
  temp : 0 < R
  tol : 0 < ε
  big : 512 ≤ P
  fine : 14000 ≤ ε*g*P
  del : 0 < δ
  signal : 64*(P+R)*δ ≤ ε*g
  scale : 0 < d
  cheap : 97*((P+R)+1)*(g/4+R/2) ≤ d*δ^2

theorem make (hg : 0 < g) (hr : 0 < R) (he : 0 < ε) :
    ∃ P δ d, Plan g R ε P δ d := by
  let P := max 512 (14000/(ε*g))
  have hp : 512 ≤ P := le_max_left _ _
  have hx : 0 < P := by linarith only [hp]
  let δ := ε*g/(64*(P+R))
  have hδ : 0 < δ := by unfold δ; positivity
  let d := 97*((P+R)+1)*(g/4+R/2)/δ^2
  refine ⟨P,δ,d,hg,hr,he,hp,?_,hδ,?_,?_,?_⟩
  · rw [mul_comm (ε*g)]
    exact (div_le_iff₀ (by positivity : 0 < ε*g)).mp (le_max_right _ _)
  · rw [mul_comm]
    exact (div_mul_cancel₀ (ε*g) (by positivity : 64*(P+R) ≠ 0)).le
  · unfold d
    positivity
  exact (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).ge

theorem Plan.cell (h : Plan g R ε P δ d) (ht : 0 < T) (hr : T ≤ R) :
    ∃ (n : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1/1024 ∧ (n+1:ℝ)*(2*a)*T = 1 ∧
      1/(2*a) ≤ P+R ∧ 7000*a/g ≤ ε/4 := by
  have hp : 0 < P := by linarith only [h.big]
  obtain ⟨n,b,hb,h₀,h₁⟩ := Warm.grid ht P hp
  have hq := (show 0 < 1/(P+T) by positivity).trans_le h₀
  refine ⟨n,b/2,by positivity,?_,?_,?_,?_⟩
  · linarith only [h₁,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<512) h.big]
  · rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),div_le_iff₀ hq]
    linarith only [(div_le_iff₀ (by positivity : 0 < P+T)).mp h₀,
      mul_le_mul_of_nonneg_right hr hq.le]
  · rw [div_le_div_iff₀ h.spin (by norm_num)]
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h.fine,(le_div_iff₀ hp).mp h₁]

end Bragg

end Kondo
