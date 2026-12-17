import GridVariance
import SlotBound

/-!
# Polynomial graph sampler

A full challenge is sampled by drawing all columns and an unrestricted
coefficient vector. Deletion and on-graph sampling use the same role order.
-/
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Poly
open Roots Grid Challenge

abbrev Point (k : ℕ) (B K : Type*) := Fin k × B × K
abbrev Draw (k : ℕ) (B K : Type*) := (Fin k → B) × Vec K k
abbrev Seed (n : ℕ) (B : Type*) := Fin (n+1) × (Fin n → B)

variable {n k : ℕ} {K B : Type*} [Field K]

def col (E : Fin k × B ↪ K) (i : Fin k) : B ↪ K :=
  ⟨fun x => E (i,x),fun _ _ h => congrArg Prod.snd (E.injective h)⟩

def cell (E : Fin k × B ↪ K) (v : Vec K k) (i : Fin k) (b : B) : Point k B K :=
  (i,b,value v (E (i,b)))

def graph (E : Fin k × B ↪ K) (v : Vec K k) : Set (Point k B K) :=
  {p | value v (E (p.1,p.2.1)) = p.2.2}

def draw (E : Fin k × B ↪ K) (u : Draw k B K) : Finset (Point k B K) :=
  univ.image (fun i => cell E u.2 i (u.1 i))

def read (E : Fin (n+1) × B ↪ K) (v : Vec K (n+1)) (o : Seed n B) :
    Finset (Point (n+1) B K) :=
  univ.image (fun i => cell E v (o.1.succAbove i) (o.2 i))

def shift (E : Fin (n+1) × B ↪ K) (o : Seed n B) (u : K) : Vec K (n+1) :=
  direction (fun i => col E (o.1.succAbove i)) o.2 u

lemma full (E : Fin k × B ↪ K) (u : Draw k B K) : (draw E u).card = k := by
  rw [draw,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,
    Fintype.card_fin]

lemma on_graph (E : Fin (n+1) × B ↪ K) (v : Vec K (n+1)) (o : Seed n B) :
    ↑(read E v o) ⊆ graph E v := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact rfl

lemma unchanged_read (E : Fin (n+1) × B ↪ K) (v : Vec K (n+1)) (o : Seed n B) (u : K) :
    read E (v + shift E o u) o = read E v o := by
  apply image_congr
  intro i _
  have h := congrFun (unchanged (fun j => col E (o.1.succAbove j)) o.2 u v) i
  exact congrArg (fun y => (o.1.succAbove i, o.2 i, y)) h

lemma erase_eq
    (E : Fin (n+1) × B ↪ K) (x : Fin (n+1) → B) (v : Vec K (n+1)) (j : Fin (n+1)) :
    (draw E (x,v)).erase (cell E v j (x j)) = read E v (j,fun i => x (j.succAbove i)) := by
  ext p
  rw [mem_erase]
  constructor
  · rintro ⟨hn,hp⟩
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (show b ≠ j by rintro rfl; exact hn rfl)
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  · intro hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨fun h => j.succAbove_ne i (congrArg Prod.fst h),
      mem_image.mpr ⟨j.succAbove i,mem_univ _,rfl⟩⟩
end Flagship.Poly
