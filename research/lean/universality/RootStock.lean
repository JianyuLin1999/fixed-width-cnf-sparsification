import RootCover

/-!
# A fixed list of linear reservoirs for every small exceptional set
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

variable {B₁ B₂ B₃ : Finset (Patch n)} {b₁ b₂ : Patch n}
variable {𝒯 : Finset (Finset (Fin n))}

theorem stock (hl : 0 < L) (hn : 8*L*(K+1) ≤ n)
    (hw : (8:ℝ)*L*((K:ℝ)+1) ≤ ω) :
    ∃ Q : Host n, Q.card = L ∧ Set.PairwiseDisjoint (Q : Set (Finset (Fin n))) id ∧
      ∀ X : Finset (Fin n), X.card*ω ≤ (n:ℝ) → ∀ T ∈ Q, spacious T X K (4*L) := by
  let j := n/(2*L)
  have hl' : 0 < 2*L := by omega
  have hj : 0 < j := (Nat.le_div_iff_mul_le hl').mpr (by nlinarith)
  obtain ⟨P,hp,hm⟩ := many_rows n (show 0 < 2*j by omega)
  have he : L ≤ P.card := by
    by_contra! h
    have hr := Nat.mul_le_mul_right (2*j) h
    have hd : j*(2*L) ≤ n := Nat.div_mul_le_self ..
    nlinarith
  obtain ⟨Q,hq⟩ := powersetCard_nonempty.mpr he
  obtain ⟨hq,hc⟩ := mem_powersetCard.mp hq
  refine ⟨Q,hc,?_,?_⟩
  · intro S hs T ht hne
    exact disjoint_left.mpr fun x hx hx' => hne (hp.2 _ (hq hs) _ (hq ht) _ hx hx')
  intro X hx T ht S hs
  have hc : T.card = 2*j := hp.1 _ (hq ht)
  have h₁ : n ≤ 4*L*j := by
    have h₂ : n < j*(2*L)+2*L := Nat.lt_div_mul_add hl'
    nlinarith
  have h₃ : X.card*(K+1)*(8*L) ≤ n := by
    have h₄ := (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg X.card)).trans hx
    rw [show (X.card:ℝ)*(8*L*((K:ℝ)+1)) = X.card*(K+1)*(8*(L:ℝ)) by ring] at h₄
    exact_mod_cast h₄
  have h₅ : X.card*(K+1)+K ≤ j := by
    apply Nat.le_of_mul_le_mul_right _ hl'
    nlinarith
  exact ⟨j,by have := card_le_card_sdiff_add_card (s:=T) (t:=S);omega,h₁⟩

end
end Flagship.Containers.Routing.Universality.Pivot
