module

public import Kondo.ChainSolve
public import Kondo.ChainNil

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}
variable {W Z : I → Wire I M} {w : Wire I M}
variable [Fintype I] [Fintype M]

def weighted (dt : ℝ) (C : I → I → ℝ) (i j : I) := dt*C i j

def Loaded (W : I → Wire I M) (dt : ℝ) (C U : I → I → ℝ) (P Q : I → Poly I M) :=
  Driven W (weighted dt C) (P + wind W U letter) Q

theorem Loaded.eval (h : Loaded W dt C U P Q) (hg : Step C U J G) (i : I) :
    evalF (Q i) (boundary G) = evalF (P i) (boundary G) +
      evalF (W i) (fun k => (∑ j, U k.2 j * boundary G (k.1,[j])) +
        ∑ j, dt*C k.2 j * evalF (Q j) (boundary (trail G k.1))) := by
  rw [h i,hg.clip,evalF_add,Pi.add_apply,evalF_add,add_assoc,wind_eval,wind_eval]
  simp only [letter,evalF_single,one_mul,extendMark,List.nil_append,evalF_fuse,weighted]
  rfl

theorem Loaded.exact (h : Loaded W dt C U P Q)
    (hv : ∀ i, V i = N i + embedWire (W i))
    (he : ∀ i, Exact C U (joined dt C V) (N i) (P i))
    (hw : Lines W d q a) (hd : Travel d) (hq : 0 < q) (hs : 0 ≤ s)
    (hh : Rows (weighted dt C) d s) (hc : a*s ≤ 1/2) (i : I) :
    Exact C U (joined dt C V) (V i) (Q i) := by
  intro G hg
  let Y (i : I) (m : List M) := evalF (Q i) (boundary (trail G m)) -
    evalF (V i) (sample (trail G m))
  have hy (i : I) (m : List M) (hm : Fintype.card M < m.length) : Y i m = 0 := by
    simp [Y,hg.trail_long hm,boundary,sample,evalF]
  have hx (i : I) (m : List M) : Y i m =
      evalF (W i) (fun k => ∑ j, weighted dt C k.2 j * Y j (k.1++m)) := by
    change evalF (Q i) _ - evalF (V i) _ = _
    rw [h.eval (hg.trail m),he i _ (hg.trail m),hv i,evalF_add,embed_eval,
      add_sub_add_left_eq_sub,← evalF_diff]
    apply evalF_same
    intro k _
    rw [(hg.trail m).first,add_sub_add_left_eq_sub,← sum_sub_distrib,trail_add]
    exact sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  have he := hw.fade hd hq hs hh hc Y hy hx i []
  have hn : trail G [] = G := by funext k; simp [trail,extendMark]
  unfold Y at he
  rw [hn] at he
  exact sub_eq_zero.mp he

end Reduction

end Kondo
