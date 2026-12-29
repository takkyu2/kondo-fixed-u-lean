module

public import Kondo.LadderFlowCarry
public import Kondo.LadderFlowBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}

theorem first_account (z : Detailed E n dt T)
    (hq : 0 < q) (hd : 0 < δ) (hδ : δ ≤ 1/2^29)
    (hg : |g| * q ≤ δ/2) (hu : |u| ≤ δ/2^102) :
    AtScale (interaction (X:=MeshBox m n) g u) dt q δ 1 := by
  refine ⟨⟨ranges_travel z.step (by norm_num [tariff]),hd,hδ,zero_lt_one,le_rfl,hq,
    interaction_odd _ _,?_,initial_lines hg hq _ _ _ z.step⟩,?_⟩
  · rw [rest_initial]
    intro i
    rw [travelPrice,hubbard_cost (ranges_zero _ _)]
    norm_num [sourceSize,cubicScale,highPrice,amp]
    linarith only [hu]
  intro D hD
  exact zero_entry (hD.pull locale) hq hd (initial_mass hD hq hg u n)
    (initial_zero _ _) (physical_screens z)

theorem Solved.initial
    (k : Solved dt (hard E n dt T (descend 1)) (identityRow _) (travelPrice dt 1)
      q δ 1 (interaction g u) P Q) (z : Detailed E n dt T)
    (hg : |g| * q ≤ δ/2) (ht : Homogeneous locale (cables Q))
    (hr : ∀ l, 0 < l → l ≤ descend 1 →
      ‖unmarked (cables P) * panes m n dt l‖ ≤ δ/2^20*l*Real.sqrt (Real.sqrt 1)/256)
    (hw : ∀ l, 0 < l → unmarked (cables (push (identityRow _) Q)) * panes m n dt l =
      panes m n dt l * unmarked (cables (push (identityRow _) Q))) :
    AtScale (push (identityRow _) Q) dt q δ (descend 1) := by
  apply k.carry z _ hw
  intro D hD
  have hq := k.level.account
  have hd := k.level.pos
  have hw₀ := initial_mass hD hq hg u n
  have he := zero_entry (hD.pull locale) hq hd hw₀ (initial_zero _ _) (physical_screens z)
  apply k.annotation z ht (by simpa using first_pin z) hD he _ _ _ _ _ hr
  · apply Mesh.from_rows zero_le_one
    intro i
    simp [identityRow,apply_ite abs]
  · intro l _
    ext i j
    simp [Matrix.mul_apply,identityRow]
  · rw [initial_zero _ _,zero_mul,norm_zero]
    positivity
  · rw [initial_zero _ _,mul_zero,norm_zero]
    positivity
  let A := Matrix.of (identityRow (Place m n))
  have hu : ‖A‖ ≤ 1 := by
    apply Mesh.from_rows zero_le_one
    intro i
    simp [A,identityRow,apply_ite abs]
  exact (hw₀.both ((hD.pull _).fee hq zero_lt_one) (by positivity) hu).le (by linarith)

end Reduction

end Kondo
