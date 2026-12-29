module

public import Kondo.BeamFinal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

variable {δ d : ℝ} {x : Fog V n} {Y : List (Fog V n)}

def mist (A : Matrix (Slot V n) (Slot V n) ℝ) (i : Strand V n) : Fog V n :=
  ((i.1,i.2.2),A i.2.1)

theorem mist_conduit (A : Matrix (Slot V n) (Slot V n) ℝ) (i : Strand V n) :
    veil (mist A i) = conduit A i := by
  rw [mist,unfold_veil]
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom,conduit,Matrix.of_apply]
  rcases i with ⟨u,x,t⟩
  rcases j with ⟨w,y,r⟩
  by_cases h : u=w
  · by_cases hs : t=r
    · simp [h,hs]
    simp [hs,Ne.symm hs]
  simp [h,Ne.symm h]

theorem Lab.short_rows [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hen : Even n) (hδ : 0 ≤ δ) (hd : 0 ≤ d) {A : Matrix (Slot V n) (Slot V n) ℝ}
    (ha : ∀ i, Light δ d (mist A i)) {W : List (Strand V n)}
    (he : (-1:ℝ)^W.length = 1) (hr : W.length + l.length ≤ r) :
    |spread (z.value l) (W.map (conduit A))| ≤ z.mass * d^W.length + z.small r n δ := by
  have h := z.short (Y := W.map (mist A)) (l := l) hn hm hen hδ hd (by
    intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact ha i)
    (by simpa using he) (r := r) (by simpa using hr)
  simpa only [List.map_map,Function.comp_def,mist_conduit,List.length_map] using h

end Chrono

end Reduction

end Kondo
