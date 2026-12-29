module

public import Kondo.SiteRGLaw
public import Kondo.SiteRGInitial

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Gas Kondo.Gas.Hub

variable {X L I M : Type} {dt u g : ℝ} {G : List I → ℝ}
  {C : I → I → ℝ} {B : L → L → ℝ} {φ : X → ℝ} {s : List X}
  {x : X} {a b : Fork I} {T : Gas.Field X → I} {f : Obs X}

variable [Fintype X] {F : Gas.Field X → Gas.Field X → ℝ}

theorem effective_seed (hf : ∀ i j, F j i = -F i j) (hs : Surface s) (dt g u : ℝ)
    (φ : X → ℝ) (f : Obs X) :
    Effective (seed s dt g u φ f) dt F (identityRow _) F (interaction g u) := by
  refine ⟨hf,interaction_odd _ _,?_⟩
  intro L B T h
  have he : unfoldWeight (seed s dt g u φ f) F (identityRow _) B T =
      history (expand T s dt g u φ B) f := funext fun m =>
    funext fun Y => initial_eq h _ _ _ _ _ _ _ _
  rw [he]
  exact expansion_law h.1 hs _ _ _ _ _ _

def tagSeed (W : Weight I M) (O : Poly I M) : Weight I M :=
  fun m G => evalF O fun k => W (k.1++m) fun X => G (X++k.2)

theorem observes_tag [Fintype I] [DecidableEq I] {F : I → I → ℝ}
    (W : Weight I M) (O : Poly I M) :
    Observes W (tagSeed W O) F (identityRow _) F O := by
  intro L B T h m Y
  have hc (x y : I ⊕ L) :
      B (x.elim T id) (y.elim T id) = extend F (identityRow _) B T x y := by
    rcases x with i|a <;> rcases y with j|b
    · exact h.2 _ _
    · simp [extend,identityRow]
    · simp [extend,identityRow,h.1 (T j)]
    rfl
  have he (A : List I) (Y : List L) :
      pf (extend F (identityRow _) B T) (A.map Sum.inl ++ Y.map Sum.inr) =
      pf B (A.map T ++ Y) := by
    rw [← pf_map B (Sum.elim T id) _ hc,List.map_append,List.map_map,List.map_map]
    change pf B (A.map T ++ Y.map id) = _
    rw [List.map_id]
  unfold unfoldWeight tagSeed insertions
  congr 1
  funext k
  apply congrArg (W (k.1++m))
  funext X
  exact (he (X++k.2) Y).trans ((by rw [List.map_append,List.append_assoc] :
    pf B ((X++k.2).map T ++ Y) = pf B (X.map T ++ (k.2.map T ++ Y))).trans
      (he X (k.2.map T ++ Y)).symm)

end Reduction

end Kondo
