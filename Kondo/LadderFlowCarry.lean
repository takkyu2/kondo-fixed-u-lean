module

public import Kondo.LadderFlowGrid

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

theorem travel_change (dt s : ℝ) :
    travelPrice (m:=m) (n:=n) dt (descend s) =
      fun i j => (1/2^32)*travelPrice dt s i j := by
  funext i j
  unfold travelPrice ranges liftedDist tariff descend
  ring

theorem Solved.carry (k : Solved dt C U (travelPrice dt s) q δ s V P Q)
    (z : Detailed E n dt T)
    (hc : ∀ {D}, TicketMap D → Cascade (panes m n dt)
      (cables V) (cables P) (cables Q)
      (Matrix.of (weighted dt C)) (Matrix.of U) (via locale D) q δ s)
    (hw : ∀ l, 0 < l → unmarked (cables (push U Q)) * panes m n dt l =
      panes m n dt l * unmarked (cables (push U Q))) :
    AtScale (push U Q) dt q δ (descend s) := by
  have h : Ledgers (panes m n dt) (push U Q) q δ (descend s) := by
    intro D hD
    rw [k.matrix] at hw ⊢
    exact (hc hD).next hw
  have h0 : TicketMap (fun _ _ : Cube m => (0:ℝ)) :=
    ⟨fun _ _ => le_rfl,fun _ => by simp⟩
  exact ⟨k.pass (ranges_travel z.step (by unfold tariff; positivity))
    (travel_change dt s) (h h0).feed,h⟩

theorem Solved.regular
    (k : Solved dt (band E n dt T s (descend s)) (shutter m n dt s)
      (travelPrice dt s) q δ s V P Q)
    (z : Detailed E n dt T) (hv : Ledgers (panes m n dt) V q δ s)
    (ht : Homogeneous locale (cables Q))
    (hr : ∀ l, 0 < l → l ≤ descend s →
      ‖unmarked (cables P) * panes m n dt l‖ ≤ δ/2^20*l*Real.sqrt (Real.sqrt s)/256)
    (hw : ∀ l, 0 < l → unmarked (cables (push (shutter m n dt s) Q)) * panes m n dt l =
      panes m n dt l * unmarked (cables (push (shutter m n dt s) Q))) :
    AtScale (push (shutter m n dt s) Q) dt q δ (descend s) := by
  apply k.carry z _ hw
  intro D hD
  have p := physical_screens z
  have hs := k.level.scale
  apply k.annotation z ht (grid_pin z hs k.level.unit) hD (hv hD) _ _ _ _ _ hr
  · change ‖shutter m n dt s‖ ≤ 1
    exact conduit_norm (z.slice hs).2.1
  · intro l hl
    change shutter m n dt s * _ = _ * shutter m n dt s
    rw [shutter_eq,mul_assoc,p.comm hs hl,← mul_assoc,p.comm hs hl,mul_assoc]
  · change ‖_ * shutter m n dt s‖ ≤ _
    rw [shutter_eq]
    exact (hv hD).direct
  · change ‖shutter m n dt s * _‖ ≤ _
    rw [shutter_eq]
    exact (hv hD).direct_left
  change Mass (both (shutter m n dt s) _) _ _
  rw [shutter_eq]
  exact (hv hD).enter p

end Reduction

end Kondo
