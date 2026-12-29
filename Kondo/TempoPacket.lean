module

public import Kondo.TempoForce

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

abbrev Pick (V : Type) (n : ℕ) := List (Token (Slot V n))

def Masked (l : Pick V n) (M : Set (Fin n)) := ∀ x ∈ l.map Prod.fst, x.1 ∈ M

def markedRow (l : Pick V n) (k : Fin n) :=
  spool ∅ (impose l (blank _ _)) k

variable {l : Pick V n}

theorem spool_congr {a c : Mask V n} (h : ∀ i, a (k,i) = c (k,i)) :
    spool ∅ a k = spool ∅ c k := by
  simp only [spool,passSites,Set.notMem_empty,↓reduceIte,bandSites,backwards_map]
  exact congrArg (fun D => backwards D (siteList V)) (funext fun i => by simp [particle,h])

theorem spool_blank (k : Fin n) :
    spool ∅ (blank (Slot V n) Mark) k = 1 := by
  unfold spool
  generalize passSites V ∅ k = L
  induction L with
  | nil => rfl
  | cons i L ih => simp [backwards_cons,ih,particle,blank]

theorem marked_skip (h : Masked l M) (hk : k ∉ M) : markedRow l k = 1 := by
  refine (spool_congr ?_).trans (spool_blank k)
  exact fun i => impose_out _ (fun hm => hk (h _ hm))

theorem spool_split (h : Masked l M) (hb : restricts (stream V M) b) (k : Fin n) :
    spool ∅ (impose l b) k = markedRow l k * spool M b k := by
  by_cases hk : k ∈ M
  · rw [show spool M b k = 1 by simp [spool,passSites,hk,backwards],mul_one]
    apply spool_congr
    intro i
    exact impose_eq _ (hb _ (by simp [stream_filter,hk]))
  rw [marked_skip h hk,one_mul]
  have he : spool M b k = spool ∅ b k := by simp [spool,passSites,hk]
  rw [he]
  exact spool_congr fun i => impose_out _ (fun hm => hk (h _ hm))

end Chrono

end Reduction

end Kondo
