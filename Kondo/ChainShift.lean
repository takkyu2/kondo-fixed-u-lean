module

public import Kondo.ChainKey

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

def trail (G : Input I M) (m : List M) : Input I M :=
  fun k => G (extendMark m k)

theorem trail_add (G : Input I M) (m l : List M) :
    trail (trail G m) l = trail G (l++m) := by
  funext k
  simp only [trail,extendMark,List.append_assoc]

theorem sample_trail (G : Input I M) (m : List M) (k : Key I M) :
    sample (trail G m) k = sample G (extendMark m k) := rfl

theorem boundary_trail (G : Input I M) (m : List M) (k : Key I M) :
    boundary (trail G m) k = boundary G (extendMark m k) := rfl

variable [Fintype I] [Fintype M]

theorem Step.trail (h : Step C U J G) (m : List M) :
    Step C U J (Reduction.trail G m) := by
  refine ⟨fun _ => h.skew _,?_,?_⟩
  · intro k A hn
    have hv := h.finite (extendMark m k) A hn
    simp only [extendMark,List.length_append] at hv
    exact ⟨by omega,hv.2⟩
  intro k i
  rw [show Reduction.trail G m k = G (extendMark m k) by rfl,h.root]
  simp only [tailTest,layerTest,Reduction.trail,tailKey,markKey,extendMark,List.append_assoc]

theorem Step.first (h : Step C U (joined dt C V) G) (m : List M) (i : I) :
    sample G (m,[i]) = ∑ j, U i j * boundary G (m,[j]) +
      ∑ j, dt*C i j * evalF (V j) (sample (Reduction.trail G m)) := by
  have he := congrFun (h.root (m,[]) i) []
  rw [remainder,cut_nil,sub_zero,Pi.add_apply] at he
  rw [← joined_eval]
  simp only [layerTest,tailTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    List.length_nil,pow_zero,one_mul,tailKey,markKey,List.append_nil] at he
  exact he

end Reduction

end Kondo
