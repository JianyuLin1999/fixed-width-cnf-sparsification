import TilingAssembly

/-!
# Concatenation and repetition of word partitions
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}
variable {ι κ : Type} {g : ι → Fin t → Cell b} {h : κ → Fin n → Cell b}

def join (g : ι → Fin t → Cell b) (h : κ → Fin n → Cell b) (z : ι × κ) :=
  Fin.append (g z.1) (h z.2)

theorem join_fits {z : ι × κ} {W : Pattern (t+n) b} :
    Fits (join g h z) W ↔
      Fits (g z.1) (fun u => W (Fin.castAdd n u)) ∧
      Fits (h z.2) (fun u => W (Fin.natAdd t u)) := by
  constructor
  · intro hw
    exact ⟨fun u => by simpa [join] using hw (Fin.castAdd n u),
      fun u => by simpa [join] using hw (Fin.natAdd t u)⟩
  rintro ⟨hg,hh⟩ u
  refine Fin.addCases ?_ ?_ u
  · intro i
    simpa [join] using hg i
  intro i
  simpa [join] using hh i

theorem Tiling.joined {d : ℕ} (hg : Tiling g s) (hh : Tiling h d) :
    Tiling (join g h) (s+d) where
  cover W := by
    obtain ⟨i,hi,h₁⟩ := hg.cover (fun u => W (Fin.castAdd n u))
    obtain ⟨j,hj,h₂⟩ := hh.cover (fun u => W (Fin.natAdd t u))
    refine ⟨(i,j),join_fits.mpr ⟨hi,hj⟩,fun z hz => ?_⟩
    obtain ⟨hx,hy⟩ := join_fits.mp hz
    exact Prod.ext (h₁ _ hx) (h₂ _ hy)
  saving z := by
    rw [gain, Fin.sum_univ_add]
    simpa [gain,join] using Nat.add_le_add (hg.saving z.1) (hh.saving z.2)

def Tiled (t b s : ℕ) :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → Fin t → Cell b), Tiling g s

theorem points (t b : ℕ) : Tiled t b 0 := by
  refine ⟨Pattern t b,inferInstance,fun w u => Cell.point (w u),?_,fun _ => Nat.zero_le _⟩
  exact fun w => ⟨w,fun _ => rfl,fun _ h => funext fun u => (h u).symm⟩

theorem Tiled.plus {d : ℕ} (ht : Tiled t b s) (hn : Tiled n b d) :
    Tiled (t+n) b (s+d) := by
  obtain ⟨ι,_,g,hg⟩ := ht
  obtain ⟨κ,_,h,hh⟩ := hn
  exact ⟨ι × κ,inferInstance,join g h,hg.joined hh⟩

theorem Tiled.times (ht : Tiled t b s) (k : ℕ) : Tiled (t*k) b (s*k) := by
  induction k with
  | zero => simpa using points 0 b
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.plus ht

theorem Tiled.general (ht : Tiled t b s) (n : ℕ) : Tiled n b (s*(n/t)) := by
  have h := (ht.times (n/t)).plus (points (n%t) b)
  rwa [Nat.div_add_mod,add_zero] at h

theorem Tiled.partition (ht : Tiled t b s) : 1 ∈ prices t b s := by
  obtain ⟨ι,_,g,hg⟩ := ht
  exact hg.partition

end
end Flagship.Binary.Multiplicity.Boxes
