import SampleCompressionExchangeDepth

/-! On a fixed nonempty set of active inputs, both answers to
every input of a genuine exchange family must leave a deep adaptive
tree on those same inputs. This gives a peeling criterion. -/
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X Y : Type} {H : Set (X → Bool)} {k n : ℕ}
variable {F : Finset (Sample X)} {T A : Sample X} {Z : Set X}

def side (H : Set (X → Bool)) (x : X) (b : Bool) := {f | f ∈ H ∧ f x = b}

def Branch (Z : Set X) : ℕ → Set (X → Bool) → Prop
  | 0, J => J.Nonempty
  | n+1, J => ∃ x ∈ Z, ∀ b : Bool, Branch Z n (side J x b)

def Peels (H : Set (X → Bool)) (k : ℕ) :=
  ∀ Z : Set X, Z.Finite → Z.Nonempty → ∃ x ∈ Z, ∃ b : Bool, ¬ Branch Z k (side H x b)

def audience (F : Finset (Sample X)) : Set X :=
  {x | ∀ b : Bool, ∃ V ∈ F, (x,b) ∈ V}

lemma audience_mem (h : Core H k F) (hk : 0 < k) (ht : T ∈ F)
    {x : X} (mv : Move H F T x) : x ∈ audience F := by
  intro b
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < T.card by rwa [(h.legal _ ht).2])
  exact ⟨_,(mv.2 b).2 _ hp,Finset.mem_insert_self _ _⟩

lemma Branch.nonempty (hb : Branch Z n H) : H.Nonempty := by
  induction n generalizing H with
  | zero => exact hb
  | succ n ih =>
    obtain ⟨x,_,h⟩ := hb
    obtain ⟨g,hg,_⟩ := ih (h false)
    exact ⟨g,hg⟩

lemma Core.branch (h : Core H k F) (hk : 0 < k) (ht : T ∈ F)
    (sub : A ⊆ T) (size : n+A.card ≤ k+1) : Branch (audience F) n (version H A) := by
  induction n generalizing T A with
  | zero =>
    obtain ⟨g,hg,fit⟩ := below (h.legal _ ht).1 sub
    exact ⟨g,hg,fit⟩
  | succ n ih =>
    obtain ⟨x,mv⟩ := h.move T ht
    refine ⟨x,audience_mem h hk ht mv,fun b => ?_⟩
    change Branch _ _ {g | g ∈ version H A ∧ g x = b}
    rw [← version_insert]
    by_cases eq : n = 0
    · subst n
      obtain ⟨g,hg,fit⟩ := below (mv.2 b).1 (Finset.insert_subset_insert _ sub)
      exact ⟨g,hg,fit⟩
    obtain ⟨p,hp,out,_⟩ := available h ht (A := A) (B := ∅)
      (by rw [Finset.card_empty]; omega)
    apply ih ((mv.2 b).2 _ hp)
    · apply Finset.insert_subset_insert
      exact fun q hq => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hq),sub hq⟩
    have lim := Finset.card_insert_le (x,b) A
    omega

lemma Core.persistent (h : Core H k F) (hk : 0 < k) (x : X) (hx : x ∈ audience F)
    (b : Bool) : Branch (audience F) k (side H x b) := by
  obtain ⟨T,ht,hp⟩ := hx b
  have eq : side H x b = version H {(x,b)} := by
    ext g
    simp [side,version,Fits]
  rw [eq]
  exact h.branch hk ht (Finset.singleton_subset_iff.mpr hp) (by simp)

lemma Branch.map (e : Y → X) {J : Set (Y → Bool)} {S : Set Y}
    (ht : Branch S n J) (hz : ∀ y ∈ S, e y ∈ Z)
    (lift : ∀ g ∈ J, ∃ f ∈ H, f ∘ e = g) : Branch Z n H := by
  induction n generalizing H J with
  | zero =>
    obtain ⟨g,hg⟩ := ht
    obtain ⟨f,hf,_⟩ := lift _ hg
    exact ⟨f,hf⟩
  | succ n ih =>
    obtain ⟨y,hy,hc⟩ := ht
    refine ⟨e y,hz y hy,fun b => ih (hc b) ?_⟩
    rintro g ⟨hg,he⟩
    obtain ⟨f,hf,rfl⟩ := lift g hg
    exact ⟨f,⟨hf,he⟩,rfl⟩

theorem peel_bound (hk : 0 < k) (hp : Peels H k) : Compressible H k := by
  by_contra hn
  obtain ⟨Y,F,h,_⟩ := witness hn
  obtain ⟨T,ht⟩ := h.nonempty
  obtain ⟨x,mv⟩ := h.move _ ht
  let Z : Set X := Subtype.val '' audience F
  have ne : Z.Nonempty := ⟨x.val,x,audience_mem h hk ht mv,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,b,bad⟩ := hp Z ((Set.toFinite (audience F)).image Subtype.val) ne
  apply bad
  refine (h.persistent hk _ hy b).map Subtype.val (fun u hu => ⟨u,hu,rfl⟩) ?_
  rintro _ ⟨⟨g,hg,rfl⟩,he⟩
  exact ⟨g,⟨hg,he⟩,rfl⟩

#print axioms Core.persistent
#print axioms peel_bound

end SampleCompression.SeedResearch.Exchange
