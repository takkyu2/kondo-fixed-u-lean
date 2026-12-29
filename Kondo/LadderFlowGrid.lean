module

public import Kondo.LadderFlowSource
public import Kondo.LadderFlowNext
public import Kondo.LadderFlowEntry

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

def locale (x : Marked m n) : Cube m := x.1.2

def Ledgers (F : ℝ → Matrix (Place m n) (Place m n) ℝ)
    (V : Place m n → Poly (Place m n) (Marked m n)) (q δ s : ℝ) :=
  ∀ {D : Cube m → Cube m → ℝ}, TicketMap D →
    Funded F (cables V) (via locale D) q δ s

def AtScale (V : Place m n → Poly (Place m n) (Marked m n)) (dt q δ s : ℝ) :=
  Level V (travelPrice dt s) q δ s ∧ Ledgers (panes m n dt) V q δ s

theorem Solved.cross (k : Solved dt C U (travelPrice dt s) q δ s V P Q)
    (hD : TicketMap D) (ht : Homogeneous locale (cables Q))
    (hp : FieldPin (Matrix.of (weighted dt C)) (128*s)) (hl : 0 < l) (hs : l ≤ descend s) :
    Anchored (Matrix.of (weighted dt C)) (cables Q) (via locale D)
      (q*l) (2^12*δ*s*l) := by
  have h := k.level
  have hs' := h.scale
  have hd := h.pos
  have he := ht.anchor hD hp h.account hl (half_descend hs' hs)
    (by positivity) (by positivity) k.bare
  intro i z
  exact (he i z).trans (by field_simp;norm_num)

theorem Solved.annotation (k : Solved dt C U (travelPrice dt s) q δ s V P Q)
    (hz : Detailed E n dt T)
    (ht : Homogeneous locale (cables Q))
    (hp : FieldPin (Matrix.of (weighted dt C)) (128*s))
    (hD : TicketMap D)
    (hW : Funded (panes m n dt) (cables V) (via locale D) q δ s)
    (hu : ‖Matrix.of U‖ ≤ 1)
    (hc : ∀ l, 0 < l → Matrix.of U * panes m n dt l = panes m n dt l * Matrix.of U)
    (hx : ‖unmarked (cables V) * Matrix.of U‖ ≤ δ/2^20*s)
    (hx' : ‖Matrix.of U * unmarked (cables V)‖ ≤ δ/2^20*s)
    (hw : Mass (both (Matrix.of U) (cables V)) (priceAt (via locale D) q s) (δ*s))
    (hr : ∀ l, 0 < l → l ≤ descend s →
      ‖unmarked (cables P) * panes m n dt l‖ ≤ δ/2^20*l*Real.sqrt (Real.sqrt s)/256) :
    Cascade (panes m n dt) (cables V) (cables P) (cables Q)
      (Matrix.of (weighted dt C)) (Matrix.of U) (via locale D) q δ s :=
  ⟨hW,k.level.small,k.level.unit,physical_screens hz,k.gate.op,hu,hc,hx,hx',hw,
    k.full.response.recur,hr,k.ink (hD.pull _),
    k.traces (hD.pull _) (descend_pos k.level.scale) le_rfl,fun _ hl hs =>
      k.drain (hD.pull _) (physical_screens hz) hl hs (hr _ hl hs),
    fun _ hl hs => k.cross hD ht hp hl hs⟩

end Reduction

end Kondo
