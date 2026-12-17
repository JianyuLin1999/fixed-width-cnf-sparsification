import SharpTwo

/-!
# Both signs charged together at every variable
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


def Joint (S : Set (Assignment n)) (D z : ℝ) :=
  ∃ A, Leaves S D (8*D) A ∧ (A.card:ℝ) ≤ z ∧ ∀ G ∈ A, ∀ i,
    (Containers.variableOcc G i:ℝ) ≤ 8*D

theorem Joint.join {z z₁ z₂ : ℝ} (h₁ : Joint (splitAt S i b₁) D z₁)
    (h₂ : Joint (splitAt S i (!b₁)) D z₂) (he : z₁+z₂ ≤ z) :
    Joint S D z := by
  obtain ⟨A,hA,ha,hu⟩ := h₁
  obtain ⟨B,hB,hb,hv⟩ := h₂
  refine ⟨_,hA.join hB,le_trans ?_ ((add_le_add ha hb).trans he),
    fun _ hg => (mem_union.mp hg).elim (hu _) (hv _)⟩
  exact_mod_cast card_union_le A B

theorem light_side (hx : 0 < x) (h : ¬ Heavy F S x) (i : Fin n) :
    ∃ b, (degree (pairs F S) (i,b):ℝ) < x := by
  by_contra! he
  have hh : 0 < degree (pairs F S) (i,true) := by exact_mod_cast hx.trans_le (he true)
  obtain ⟨c,hc⟩ := card_pos.mp hh
  obtain ⟨hm,hl⟩ := hits_iff.mp hc
  exact h ⟨i,pair_live hm hl,he⟩

theorem total_polarity (hx : 2 ≤ x) (h : ¬ Heavy F S x) (hst : Stop F S D x)
    (y : Assignment n) (i : Fin n) : (Containers.variableOcc (out F S y) i:ℝ) ≤ 8*(D+x+1) := by
  change ((degree (out F S y) (i,true) + degree (out F S y) (i,false):ℕ):ℝ) ≤ _
  push_cast
  have hb (b : Bool) : (degree (out F S y) (i,b) : ℝ) ≤ degree (pairs F S) (i,b) + (1:ℝ) := by
    exact_mod_cast out_degree F S y (i,b)
  obtain ⟨b,hb'⟩ := light_side (by linarith : 0 < x) h i
  have h1 := hst.2 (i,!b)
  cases b <;> simp only [Bool.not_true,Bool.not_false] at h1 <;>
    linarith only [hb true,hb false,hx,hb',h1]

theorem joint_leaf {z : ℝ} (hs : Region F S) (hw : width 2 F) (hx : 2 ≤ x)
    (hn : ¬ Heavy F S x) (hst : Stop F S D x) (hz : 1 ≤ z) : Joint S (D+x+1) z := by
  obtain ⟨y,hy⟩ := hs.present
  have hh := hs.exact hw hy
  refine ⟨{out F S y}, ?_, by simpa using hz,fun G hg => ?_⟩
  · constructor
    · intro G hg
      rw [mem_singleton.mp hg]
      refine ⟨out_width F S y, ?_, ?_⟩
      · have h : ((out F S y).card:ℝ) ≤ (pairs F S).card + (n:ℝ) := by
          exact_mod_cast out_card F S y
        linarith only [h,hst.1]
      · intro l
        have h : (degree (out F S y) l : ℝ) ≤ degree (pairs F S) l + (1:ℝ) := by
          exact_mod_cast out_degree F S y l
        linarith only [h,hst.2 l,hx]
    · exact fun G hg => by rw [mem_singleton.mp hg,hh]
    · exact fun x hx => ⟨_,mem_singleton_self _,hh.symm ▸ hx⟩
    · exact fun _ hf _ hg _ _ _ => (mem_singleton.mp hf).trans (mem_singleton.mp hg).symm
  rw [mem_singleton.mp hg]
  exact total_polarity hx hn hst y

end
end Flagship.Binary
