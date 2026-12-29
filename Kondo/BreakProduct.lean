module

public import Kondo.BreakKick

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

open Tied

theorem rows (ho : Function.Injective o) (J : V → V → ℝ) (w : V → ℝ) (g u dt : ℝ)
    (h : Fin n → ℝ) :
    backwards (tiedFactor o J Prod.snd (clock dt) (exchangeAmp (Slot V n) g dt)
      (fun x => fieldAmp Prod.snd w (h x.1) dt x) (dt*u)) (ticks V n) =
      backwards (fun k : Fin n => Slab.motion (kinetic o J)
        (Tied.piece w g u (h k) dt) ((k.val:ℝ)*dt)) (List.finRange n) := by
  rw [ticks,backwards_flat]
  refine congrArg (fun D => backwards D (List.finRange n)) ?_
  funext k
  rw [backwards_map,Tied.piece,← backwards_motion]
  refine congrArg (fun D => backwards D (siteList V)) ?_
  funext i
  exact row_motion o J Prod.snd (clock dt) w g u (h k) dt (k,i) ho

theorem spike_row (ho : Function.Injective o) (J : V → V → ℝ) (w : V → ℝ)
    (g u a : ℝ) (hd : 0 < dt) (n : ℕ) :
    backwards (tiedFactor o J Prod.snd (clock dt) (exchangeAmp (Slot V (n+1)) g dt)
      (spike w a n) (dt*u)) (ticks V (n+1)) =
      Slab.motion (kinetic o J) (edge w g u a dt) ((n:ℝ)*dt) *
        sequenceMat (kinetic o J) (Tied.piece w g u 0 dt) dt n := by
  let h := fun k : Fin (n+1) => if k = Fin.last n then a/dt else 0
  have he : spike w a n = fun x => fieldAmp Prod.snd w (h x.1) dt x := by
    funext x
    by_cases hb : x.1 = Fin.last n <;> simp [spike,h,fieldAmp,hb,mul_div_cancel₀ a hd.ne']
  rw [he,rows ho J w g u dt h,List.finRange_succ_last,backwards_append,backwards_map,
    backwards_cons,sequenceMat,edge_eq w g u a hd]
  simp only [h,Fin.castSucc_ne_last,ite_false,ite_true,Fin.val_castSucc,Fin.val_last,
    show backwards (fun k : Fin (n+1) => Slab.motion (kinetic o J)
        (Tied.piece w g u (h k) dt) ((k.val:ℝ)*dt)) [] = 1 by rfl,one_mul]

end Impulse

end Reduction

end Kondo
