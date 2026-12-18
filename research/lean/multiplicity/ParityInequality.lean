import ParityTriple

/-!
# The parity bias of every signed binary formula with a clause deficit
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}

def Estimate (W : Finset (Fin n)) := ∀ (S : Finset (Assignment n)) G s,
  Region S G W → width 2 G → G.card + s ≤ W.card →
    (3:ℝ)^s * |subtotal S| ≤ S.card

theorem pin_bound (ih : Estimate (W.erase j)) (h : Region S G W) (hw : width 2 G)
    (hs : G.card + s ≤ W.card) (hj : j ∈ W) (hc : c ∈ G) (ha : (j,a) ∈ c) :
    (3:ℝ)^s * |subtotal (sectionAt S j a)| ≤ (sectionAt S j a).card := by
  apply ih _ _ _ (h.pin ha) (fun x hx => hw x (mem_of_mem_erase hx))
  have he := card_erase_add_one hc
  have hf := card_erase_add_one hj
  omega

theorem branch_bound (ih : Estimate (W.erase j)) (h : Region S G W) (hw : width 2 G)
    (hs : G.card + s ≤ W.card) (hj : j ∈ W) (hc : c ∈ G) (ha : (j,a) ∈ c)
    (hm : ¬Pure G j a) : (3:ℝ)^s * |subtotal S| ≤ S.card := by
  unfold Pure at hm
  push Not at hm
  obtain ⟨e,he,hd⟩ := hm
  obtain ⟨hl,hr⟩ := split S j a
  rw [hl,hr,Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : (0:ℝ) ≤ 3^s)).trans ?_
  rw [mul_add]
  exact add_le_add (pin_bound ih h hw hs hj hc ha) (pin_bound ih h hw hs hj he hd)

theorem cut_bound (ih : Estimate (W \ X)) (h : Region S G W) (hw : width 2 G)
    (hs : G.card + (s+1) ≤ W.card) (hx : Minimal G X) (hsub : X ⊆ W)
    (hi : i ∈ X) (hj : j ∈ X) (hl : Leaf G i j a d) (hp : Pure G j d) :
    (3:ℝ)^(s+1) * |subtotal S| ≤ S.card := by
  have hs' : (G \ incident G X).card + s ≤ (W \ X).card := by
    have he := card_sdiff_add_card_eq_card hsub
    have hf := card_sdiff_add_card_eq_card (show incident G X ⊆ G from filter_subset _ _)
    have hg := hx.size
    omega
  have he := ih _ _ _ (h.cut hx hw hj (!d)) (fun x hx => hw x (mem_sdiff.mp hx).1) hs'
  obtain ⟨hu,hv⟩ := hl.third h (hsub hi) (hsub hj) hp
  rw [hu,pow_succ',mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)).trans (by exact_mod_cast hv)

theorem estimate (W : Finset (Fin n)) : Estimate W := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro S G s h hw hs
    cases s with
    | zero => simpa using trivial_bound S
    | succ s =>
      obtain ⟨X,hsub,hx⟩ := minimal (G:=G) (W:=W) (by omega)
      obtain ⟨i,hi,ho | ⟨j,hj,a,d,hl⟩⟩ := hx.either hw
      · simp [h.free (hsub hi) ho]
      by_cases hp : Pure G j d
      · have hlt : W \ X ⊂ W := by
          exact ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hsub hi))).2 hi⟩
        exact cut_bound (ih _ hlt) h hw hs hx hsub hi hj hl hp
      exact branch_bound (ih _ (erase_ssubset (hsub hj))) h hw hs (hsub hj)
        hl.2.1 (by simp) hp

end
end Flagship.Binary.Parity
