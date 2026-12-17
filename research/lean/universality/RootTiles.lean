import RootBall

/-!
# Small pre-embedded regions with disjoint images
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

structure Patch (n : ℕ) where
  root : Fin n
  zone : Finset (Fin n)
  map : Fin n → Fin n

def Patch.site (b : Patch n) := b.zone.image b.map
def Patch.tail (b : Patch n) := b.site.erase b.root

structure SoundPatch (H G : Host n) (X : Finset (Fin n)) (K : ℕ) (ω p : ℝ) (b : Patch n) :
    Prop where
  placed : b.root ∈ b.site
  size : b.zone.card ≤ K
  shut : closedZone H ω p b.zone
  inj : Set.InjOn b.map b.zone
  respects : pushGraph (innerEdges H b.zone) b.map ⊆ G
  inward : ∀ v ∈ b.zone, b.map v ∈ X → stepSet H v ⊆ b.zone

def farFrom (H : Host n) (D : ℕ) (S T : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, y ∉ reach H x (D+D)

theorem farFrom.swap (hf : farFrom H D S T) : farFrom H D T S :=
  fun _ hx _ hy hr => hf _ hy _ hx (reach_rev hr)

theorem farFrom.disj (hf : farFrom H D S T) : Disjoint S T :=
  disjoint_left.mpr fun _ hx hy => hf _ hx _ hy (self_reach ..)

theorem farFrom.sub (hf : farFrom H D S T) (hs : U ⊆ S) (ht : W ⊆ T) :
    farFrom H D U W := fun _ hx _ hy => hf _ (hs hx) _ (ht hy)

structure Roster (H G : Host n) (X Y : Finset (Fin n)) (K D : ℕ) (ω p : ℝ)
    (P : Finset (Patch n)) : Prop where
  valid : ∀ b ∈ P, SoundPatch H G X K ω p b
  away : ∀ b ∈ P, farFrom H D b.zone Y
  cross : ∀ b ∈ P, ∀ c ∈ P, b ≠ c → farFrom H D b.zone c.zone ∧ Disjoint b.site c.site

variable {B₁ B₂ : Finset (Patch n)} {b₁ b₂ : Patch n}

theorem Roster.sub (hr : Roster H G X Y K D ω p B₁) (hb : B₂ ⊆ B₁) (hz : Z ⊆ Y) :
    Roster H G X Z K D ω p B₂ :=
  ⟨fun _ h => hr.valid _ (hb h),fun _ h => (hr.away _ (hb h)).sub Subset.rfl hz,
    fun _ h _ h' => hr.cross _ (hb h) _ (hb h')⟩

theorem Roster.empty (H G : Host n) (X Y : Finset (Fin n)) (K D : ℕ) (ω p : ℝ) :
    Roster H G X Y K D ω p ∅ :=
  ⟨by simp,by simp,by simp⟩

theorem Roster.roots (hr : Roster H G X Y K D ω p B₁) :
    (B₁.image Patch.root).card = B₁.card := by
  apply card_image_of_injOn
  intro b hb c hc h
  by_contra hne
  exact disjoint_left.mp (hr.cross b hb c hc hne).2 (hr.valid b hb).placed
    (h.symm ▸ (hr.valid c hc).placed)

theorem Roster.zones (hr : Roster H G X Y K D ω p B₁) :
    (B₁.biUnion Patch.zone).card ≤ B₁.card * K :=
  card_biUnion_le_card_mul _ _ _ fun _ h => (hr.valid _ h).size

theorem Roster.sites (hr : Roster H G X Y K D ω p B₁) :
    (B₁.biUnion Patch.site).card ≤ B₁.card * K :=
  card_biUnion_le_card_mul _ _ _ fun _ h => card_image_le.trans (hr.valid _ h).size

theorem Patch.by_root (b : Patch n) (h : v ∈ b.site) : v = b.root ∨ v ∈ b.tail := by
  by_cases he : v = b.root
  · exact .inl he
  exact .inr (mem_erase.mpr ⟨he,h⟩)

end
end Flagship.Containers.Routing.Universality.Pivot
