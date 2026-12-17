import RootPlaces

/-!
# A uniform lower bound for the number of choices before sampling
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

theorem places_lower (ho : o ∈ W) (ht : M+W.card ≤ T.card) (U : Finset (Fin n)) :
    U.card * M^W.card ≤ n * (places W o U T).card := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : W = {o}
    · subst W
      have hh : U.image (fun x => update (fun _ => o) o x) ⊆ places {o} o U T := by
        intro f hf
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
        refine mem_filter.mpr ⟨mem_univ _,?_,by simpa,?_,?_⟩
        · simp
        · simp
        intro v hv
        exact update_of_ne (fun h : v = o => hv (mem_singleton.mpr h)) _ _
      have hi : Injective (fun x => update (fun _ => o) o x) :=
        fun x y h => by simpa using congrFun h o
      have he := card_le_card hh
      rw [card_image_of_injective _ hi] at he
      have hn : T.card ≤ n := by simpa using card_le_card (subset_univ T)
      rw [card_singleton,pow_one,Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) he
    obtain ⟨v,hv,h'⟩ := exists_of_ssubset (show ({o} : Finset (Fin n)) ⊂ W from
      Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr ho,Ne.symm h⟩)
    have hv' : o ∈ W.erase v := mem_erase.mpr ⟨fun he => h' (mem_singleton.mpr he.symm),ho⟩
    have hi := ih _ (erase_ssubset hv) hv'
      ((Nat.add_le_add_left (card_le_card (erase_subset v W)) M).trans ht)
    have hs := places_step (notMem_erase v W) hv'
      ((Nat.add_le_add_left (card_le_card (erase_subset v W)) M).trans ht) U
    rw [insert_erase hv] at hs
    have he := card_erase_add_one hv
    conv_lhs => rw [←he,pow_succ,←mul_assoc]
    exact (Nat.mul_le_mul_right _ hi).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left n hs)

def denseArea (T : Finset (Fin n)) (K c : ℕ) : Prop :=
  ∃ M : ℕ, M + K ≤ T.card ∧ n ≤ c*M

theorem places_many (ho : o ∈ W) (hw : W.card ≤ K) (hc : 1 ≤ c)
    (ht : denseArea T K c) (U : Finset (Fin n)) (C : Host n) (hp : 0 < p) :
    U.card * shapeMass W C p ≤ n * (c:ℝ)^K * (p^C.card * (places W o U T).card) := by
  obtain ⟨M,ht,hn⟩ := ht
  have hh := places_lower ho ((Nat.add_le_add_left hw _).trans ht) U
  have he : U.card * n^W.card ≤ n * c^K * (places W o U T).card := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn W.card)).trans ?_
    rw [mul_pow,mul_left_comm,mul_comm n,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hc hw) hh
  have h : U.card * (n:ℝ)^W.card ≤ n * (c:ℝ)^K * (places W o U T).card := by exact_mod_cast he
  unfold shapeMass
  rw [←mul_assoc,mul_comm (p^_ : ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)

end
end Flagship.Containers.Routing.Universality.Pivot
