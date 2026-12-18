import OverlapSphere

/-!
# A union bound for arrays of pair choices
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

def misses (hb : 2 ≤ b) (z : Word t b) (s n : ℕ) :=
  univ.filter fun r : Fin n → Word t b => ∀ i, (cycle hb).score (r i) z ≠ s

theorem absent (hb : 2 ≤ b) (z : Word t b) (s : ℕ) :
    (univ.filter fun r => (cycle hb).score r z ≠ s).card = b^t - sphere t b s := by
  have hh := card_filter_add_card_filter_not (s:=univ) (fun r => (cycle hb).score r z = s)
  rw [sphere_size,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hh
  exact Nat.eq_sub_of_add_eq' hh

theorem missed_rows (hb : 2 ≤ b) (z : Word t b) (s n : ℕ) :
    (misses hb z s n).card = (b^t-sphere t b s)^n := by
  have h := (Fintype.prod_sum (fun _ : Fin n => fun r : Word t b =>
    if (cycle hb).score r z ≠ s then (1:ℕ) else 0)).symm
  simp only [prod_boole,mem_univ,forall_const,sum_boole,Nat.cast_id,absent,prod_const,
    card_univ,Fintype.card_fin] at h
  exact h

theorem net_exists (hb : 2 ≤ b)
    (h : b^t*(b^t-sphere t b s)^n < (b^t)^n) :
    ∃ r : Fin n → Word t b, (cycle hb).Net s r := by
  let T := univ.biUnion fun z : Word t b => misses hb z s n
  have hT : T.card < (univ : Finset (Fin n → Word t b)).card := by
    refine lt_of_le_of_lt card_biUnion_le ?_
    simpa [missed_rows,Word,Fintype.card_fun] using h
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card hT
  refine ⟨r,fun z => ?_⟩
  by_contra! hn
  apply hr
  exact mem_biUnion.mpr ⟨z,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun i => (hn i).ne⟩⟩

end
end Flagship.Binary.Multiplicity
