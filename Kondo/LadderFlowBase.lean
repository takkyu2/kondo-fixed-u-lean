module

public import Kondo.LadderFlowGrid
public import Kondo.RateFirst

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

theorem rest_initial {X : Type} (g u : ℝ) :
    rest (interaction (X:=X) g u) = hubbard u := by
  funext i
  apply evalF_ext
  intro f
  rw [rest_at,evalF_filter,interaction,evalF_add]
  simp only [coupling,hubbard,evalF_sum,evalF_single]
  simp [cubicWord]

theorem initial_wires {X : Type} (g u : ℝ) (i : Gas.Field X) :
    cables (interaction g u) i =
      ∑ a : Gas.Dir, Finsupp.single ([(i.2.1,a)],(!i.1,i.2.1,Gas.flip (Gas.axis a) i.2.2))
        (direction i.1 * angle g a * rotate i.1 a i.2.2) := by
  apply evalF_ext
  intro f
  rw [cables,wires_eval,interaction,evalF_add]
  simp only [coupling,hubbard,cubicWord,evalF_sum,evalF_single,mul_zero,add_zero]

theorem initial_zero {X : Type} (g u : ℝ) :
    unmarked (cables (interaction (X:=X) g u)) = 0 := by
  apply zero_line
  intro i j
  rw [initial_wires,← evalF_pick]
  simp only [evalF_sum,evalF_single]
  simp

theorem initial_mass (hD : TicketMap D) (hq : 0 < q) (hg : |g| * q ≤ δ/2) (u : ℝ) (n : ℕ) :
    Mass (cables (interaction (X:=MeshBox m n) g u)) (priceAt (via locale D) q 1) (δ/2) := by
  intro i
  rw [initial_wires]
  refine (budgetF_sum _ _ (fun _ => (hD.pull locale).fee hq zero_lt_one _)).trans ?_
  simp only [budgetF_single]
  simp [priceAt,ticket,collision,hits,abs_mul,Gas.Dir]
  linarith only [hg,mul_nonneg (abs_nonneg g) hq.le]

theorem initial_lines (hg : |g| * q ≤ δ/2) (hq : 0 < q) (u : ℝ) (m n : ℕ) {dt : ℝ} (hd : 0 < dt) :
    Lines (cables (interaction (X:=MeshBox m n) g u)) (travelPrice dt 1) (q*1)
      ((3/2)*δ*1) := by
  intro i
  rw [initial_wires]
  refine (budgetF_sum _ _ ?_).trans ?_
  swap
  · simp only [budgetF_single]
    simp [wireCost,travelPrice,ranges,liftedDist,meshDist_diag,Gas.Dir,abs_mul]
    linarith only [hg,mul_nonneg (abs_nonneg g) hq.le]
  · intro k
    have h := (ranges_travel (m:=m) (n:=n) hd (by norm_num [tariff] : 0 ≤ tariff 1)).nn i k.2
    unfold wireCost travelPrice
    positivity

end Reduction

end Kondo
