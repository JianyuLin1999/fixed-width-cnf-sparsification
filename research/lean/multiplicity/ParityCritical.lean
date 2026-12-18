import ParitySharp
import OverlapSharp

/-!
# Exactly two covers at the critical saving for blocks of size four
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}
open Multiplicity
variable {b t : ℕ} {w w' : Pattern t b} {u : Fin t} {o : Option (Fin b)}
variable {C : Fin m → CNF (t*b)}

theorem even_rows (hb : 0 < b) (hs : s*b ≤ t) : (b:ℝ) ∈ prices t (b*2) s := by
  have hn : (Multiplicity.pairs b).Net s (t:=t) (fun i : Fin b => fun _ => i) := by
    intro z
    have h₀ (u : Fin t) : 1 ≤ (univ.filter fun i => (Multiplicity.pairs b).meets i (z u)).card := by
      obtain ⟨i,hi⟩ := every_pair (z u)
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hh : t ≤ ∑ i : Fin b, (Multiplicity.pairs b).score (fun _ => i) z := by
      have he (i : Fin b) : (Multiplicity.pairs b).score (fun _ => i) z =
          ∑ u, if (Multiplicity.pairs b).meets i (z u) then (1:ℕ) else 0 := by
        simp [Palette.score]
      simp_rw [he]
      rw [sum_comm]
      have hx := sum_le_sum (s:=univ) (fun u _ => h₀ u)
      simpa using hx
    by_contra! h
    have : NeZero b := ⟨hb.ne'⟩
    have hu := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ => h i)
    simp at hu
    rw [mul_comm s b] at hs
    omega
  exact hn.scheme (by positivity)

theorem lift_two {L : ℝ} (h : L ∈ prices t b s) (hd : 1 ∉ prices t b s) : 2 ≤ L := by
  obtain ⟨n,C,h,hl⟩ := h
  by_contra! he
  apply hd
  refine ⟨_,C,h,fun A => ?_⟩
  have h' : (Multiplicity.load C A:ℝ) < 2 := (hl A).trans_lt he
  have h'' : Multiplicity.load C A < 2 := by exact_mod_cast h'
  exact_mod_cast (show Multiplicity.load C A ≤ 1 by omega)

theorem critical (hp : 0 < s) : IsLeast (prices (s*2) 4 s) 2 := by
  refine ⟨?_,fun _ h => lift_two h ?_⟩
  · simpa only [Nat.cast_ofNat] using even_rows (b:=2) (by decide) (le_refl (s*2))
  rintro ⟨n,C,h,hl⟩
  exact strict hp h hl

end
end Flagship.Binary.Parity
