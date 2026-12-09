# hilbert16-lean

[English](README.md)

**Uma prova em Lean 4, conferida pelo núcleo do Lean, de que H(2) ≥ 4**

[![Lean v4.37.0-rc1](https://img.shields.io/badge/Lean-v4.37.0--rc1-blue)](lean/lean-toolchain) [![Mathlib a495318](https://img.shields.io/badge/Mathlib-a495318-blue)](lean/lake-manifest.json) [![axiomas: propext, Classical.choice, Quot.sound](https://img.shields.io/badge/axiomas-propext%2C%20Classical.choice%2C%20Quot.sound-blue)](cert/axiom_audit_m8.txt) [![verificadores externos: 7 aceitaram](https://img.shields.io/badge/verificadores%20externos-7%20aceitaram-brightgreen)](notes/VERIFICATION.md) [![revisão por especialista: pendente](https://img.shields.io/badge/revis%C3%A3o%20por%20especialista-pendente-orange)](#o-que-ainda-está-pendente) [![prova escrita por: agentes de IA](https://img.shields.io/badge/prova%20escrita%20por-agentes%20de%20IA-lightgrey)](AI_CONTRIBUTIONS.md) [![licença: Apache-2.0](https://img.shields.io/badge/licen%C3%A7a-Apache--2.0-blue)](LICENSE) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24703212.svg)](https://doi.org/10.5281/zenodo.24703212)

Aqui, $H(n)$ é o número de Hilbert: o maior número de ciclos limite (órbitas fechadas isoladas)
que um campo vetorial polinomial no plano de grau no máximo $n$ pode ter. A definição admite o
valor $\infty$. $H(2) \ge 4$ diz que existe um campo quadrático com pelo menos quatro.

> [!IMPORTANT]
> **É uma prova conferida por computador de uma cota inferior já conhecida.** Não é H(2) = 4, nem
> uma solução do 16º problema de Hilbert.

A segunda parte do 16º problema de Hilbert pede o número máximo e a posição relativa dos ciclos
limite de um campo vetorial polinomial plano de grau n. O número de Hilbert é

```math
H(n) = \sup \{\, \text{número de ciclos limite de } F \;:\; F \text{ campo vetorial polinomial plano},\ \deg\, F \le n \,\} \in ℕ \cup \{\infty\}.
```

Até outubro de 2026 não se sabia se H(2) é finito. Em 6 de outubro de 2026 a OpenAI publicou um
manuscrito que afirma que H(n) é finito para todo n. A formalização em Lean que o acompanha cobre só
um caso especial, os sistemas de Liénard quínticos x' = y − F(x), y' = −x com grau de F ≤ 5 (no
máximo dois ciclos limite, e exatamente dois para algum F); até onde sabemos (dezembro de 2026), a
afirmação geral não foi verificada de forma independente. A cota inferior H(2) ≥ 4 é conhecida desde
1979–1980 (Chen e Wang; Shi). Este repositório contém uma prova dessa cota inferior conferida pelo
núcleo do Lean.

> [!NOTE]
> **Estado:** este artefato formal é publicado antes do artigo, que virá depois. As definições
> aguardam revisão humana qualificada.

Repositório: <https://github.com/henriquesuper/hilbert16-lean>. Todos os arquivos estão sob a
licença Apache 2.0, em [`LICENSE`](LICENSE). Os arquivos gerados, como os módulos de certificado
escritos pelos geradores de `cert/`, não têm cabeçalho de copyright; estão cobertos pelo `LICENSE`,
como o resto do repositório.
Oito arquivos mantêm o cabeçalho original, "Hilbert16 project", para que os hashes registrados e
as execuções aceitas continuem correspondendo a eles: os três enunciados de sanidade congelados em
`cert/sanity_frozen/`, os três correspondentes em `lean/Hilbert16/Sanity/` e os dois arquivos de
desafio em `lean/Challenge/`.
Alguns comentários do código-fonte citam notas de trabalho que não fazem parte desta versão.

## Visão geral

| Afirmação | Evidência | Limites |
|---|---|---|
| `4 ≤ HilbertNumber 2`, sem `sorry` e sem axioma além de `propext`, `Classical.choice` e `Quot.sound` | O núcleo do Lean; sete verificadores externos aceitaram o export final; o Comparator achou os enunciados iguais aos de um desafio escrito à parte | Uma cota inferior já conhecida, não H(2) = 4; as definições e os enunciados finais aguardam revisão humana qualificada; o desafio não é totalmente independente da prova |
| A mesma cota inferior por outras três definições de ciclo limite: a da OpenAI (equivalente para qualquer campo), a do Perko (α- ou ω-limite de outra trajetória) e o isolamento em relação a toda órbita periódica que toca uma vizinhança | Kernel do Lean; os sete verificadores externos aceitaram o export robusto (Mac e Linux) | Essas definições também estão neste repositório e aguardam a mesma revisão; não há desafio do Comparator para elas |

```mermaid
flowchart TD
  subgraph R["Precisa ser lido e revisado à mão"]
    A["Definições<br>Basic.lean, yuZengSystem"]
    S["Enunciados finais<br>YuZengFinal.lean"]
    O["Outras definições de ciclo limite<br>Robust/ (v1.1.0)"]
  end
  subgraph U["Não confiável"]
    P["Geradores em Python<br>cert/"] --> L["Dados dos certificados<br>bolas diádicas como literais do Lean"]
  end
  subgraph K["Conferido por máquina"]
    C["Núcleo do Lean<br>lake build, decide +kernel"] --> D["Export NDJSON<br>leanexport"]
    D --> E["Verificadores externos<br>con-ron, con-leche, nanoda,<br>leanchecker, leanchecker-paranoid,<br>lean4lean, lake check"]
    D --> F["lake comparator"]
  end
  A --> C
  S --> C
  O --> C
  L --> C
  G["Desafios do Comparator<br>lean/Challenge/"] --> F
  H["Revisão humana qualificada<br>pendente"] -.-> R
  classDef read fill:#EEEDFE,stroke:#534AB7,color:#26215C
  classDef untrusted fill:#FAEEDA,stroke:#854F0B,color:#412402
  classDef checked fill:#E1F5EE,stroke:#0F6E56,color:#04342C
  classDef pending fill:#F1EFE8,stroke:#5F5E5A,color:#2C2C2A,stroke-dasharray:4 3
  class A,S,O read
  class P,L untrusted
  class C,D,E,F checked
  class H pending
```

## Sumário

- [O que está provado em Lean](#o-que-está-provado-em-lean)
- [Trabalhos relacionados](#trabalhos-relacionados)
- [O que foi verificado, e por quem](#o-que-foi-verificado-e-por-quem)
- [O que ainda está pendente](#o-que-ainda-está-pendente)
- [Como conferir por conta própria](#como-conferir-por-conta-própria)

## O que está provado em Lean

O projeto em `lean/` prova os três teoremas abaixo. Ele usa o Lean 4.37.0-rc1, uma versão
candidata, e a revisão do Mathlib fixada em `lean/lake-manifest.json`. Não há `sorry`, nem
`native_decide`, nem axioma além de `propext`, `Classical.choice` e `Quot.sound`.

```lean
theorem four_le_hilbertNumber_two : 4 ≤ HilbertNumber 2
theorem yuZeng_numLimitCycles_ge_four : 4 ≤ yuZengSystem.numLimitCycles
theorem yuZeng_four_distinct_limitCycles :
    ∃ γ : Fin 4 → ℝ → ℝ × ℝ, ∃ T : Fin 4 → ℝ,
      (∀ i, yuZengSystem.IsLimitCycle (γ i) (T i)) ∧
      Pairwise (fun i j => range (γ i) ≠ range (γ j))
```

Os três estão em `lean/Hilbert16/YuZengFinal.lean`.

Na árvore pública, `sorry` aparece por construção só nos desafios do Comparator
(`lean/Challenge/`), nos controles de brinquedo (`cert/negctl/toy/`) e nos enunciados de sanidade
congelados (`cert/sanity_frozen/`).

**O sistema.** `yuZengSystem` é o campo quadrático

```math
\begin{aligned}
\dot x &= \lambda x - y - 10x^2 + (5+\delta)\,xy + y^2,\\
\dot y &= x + x^2 + (-25 + 8\varepsilon - 9\delta)\,xy,
\end{aligned}
```

com δ = −1/10, ε = −1/1000 e λ = −1/50 000 000. A família e esses valores dos parâmetros vêm das
eqs. (10) e (13) de Yu–Zeng (arXiv:2002.09987). Ricky Alves conferiu à mão, em 2026-11-29, que
esses coeficientes e parâmetros coincidem com as eqs. (10) e (13) do artigo. **Não** é o sistema
de Shi de 1980. Portanto o teorema não é uma formalização do teorema de Shi nem da prova de
Galias–Tucker: é uma prova diferente, assistida por computador, de que H(2) ≥ 4.

**As definições de que o enunciado depende** (`lean/Hilbert16/Basic.lean`). Quem quiser confiar
no enunciado precisa lê-las:
- órbita periódica de período `T`:
  - `0 < T`;
  - uma curva integral global `γ` do campo;
  - `γ T = γ 0`, e `γ t ≠ γ 0` para `0 < t < T`.

  Daí segue que `γ` se repete com período `T` para todo t, como prova um dos teoremas de
  sanidade;
- ciclo limite: uma órbita periódica com uma vizinhança aberta da sua imagem tal que toda órbita
  periódica cuja imagem está nessa vizinhança tem a mesma imagem;
- `numLimitCycles`: o número de imagens distintas de ciclos limite, em `ℕ∞`;
- `HilbertNumber n`: o supremo de `numLimitCycles` sobre os campos polinomiais de grau ≤ n. Fica
  em `ℕ∞` porque a finitude não está estabelecida.

**Teoremas de sanidade das definições** (`lean/Hilbert16/Sanity/`). Dezenove teoremas pequenos
testam as definições. Ficam fora do fecho do teorema final e são provados com os mesmos três
axiomas. Alguns exemplos:
- uma órbita periódica se repete para todo t;
- o centro linear ẋ = −y, ẏ = x não tem ciclo limite;
- `HilbertNumber 0 = 0`, e `HilbertNumber` é monótono;
- `yuZengSystem` tem a forma explícita acima e grau 2;
- um campo cúbico com exatamente um ciclo limite tem `numLimitCycles = 1`.

Eles testam algumas propriedades das definições, não todas. Os enunciados de sanidade foram
redigidos pelo Fable (Claude Fable 5.2, um revisor de IA), que não escreveu nem as definições nem
a prova.

**Outras definições de ciclo limite** (`lean/Hilbert16/Robust/`, novo na v1.1.0). Os livros definem
ciclo limite de mais de um jeito. A cota também vale por cada uma das definições abaixo, com os
mesmos três axiomas:
- O desafio QuinticLienard da OpenAI (openai/math, commit `3344da5`). O conjunto dos ciclos limite
  e a contagem são os mesmos que os nossos, para qualquer campo polinomial no plano
  (`OpenAIDefinitionEquivalence.limitCycleSet_eq`, `numLimitCycles_eq`).
- Perko, *Differential Equations and Dynamical Systems*, 3ª ed., §3.3, Definição 2: uma órbita
  periódica que é o conjunto α- ou ω-limite de outra trajetória. Os ciclos 1 e 3 são α-limites, e
  os ciclos 2 e 4 são ω-limites (`yuZengFourPerkoCycles`, `four_le_numPerkoLimitCycles`).
- Isolamento em relação a toda órbita periódica que *toca* uma vizinhança, e não só às que cabem
  nela. A direção fácil vale para qualquer campo (`MeetsImpliesContains.isLimitCycle_of_meets`), e
  as duas direções valem para os quatro ciclos (`yuZengFourMeetsCycles`,
  `four_le_numMeetsLimitCycles`). Para todo campo C¹ no plano, a recíproca segue da Proposição 1.22
  de Dumortier, Llibre e Artés (2006); essa recíproca geral não está formalizada.

Os enunciados-alvo da definição do Perko e da forma "toca" foram fixados em arquivos separados
antes das provas e estão congelados em `cert/robust_frozen/`.

**Controles e mutantes** (`lean/Hilbert16/Sanity/`, novo na v1.1.0). Estes arquivos testam se os
teoremas de sanidade pegariam erros plausíveis nas definições:
- **Oito mutantes:** cada um muda exatamente uma cláusula, e um teorema mostra que um enunciado de
  sanidade fica falso com ela.
- **Um controle de mesmo período,** que fecha a lacuna apontada na v1.0: um isolamento restrito a
  órbitas de mesmo período.
- **Um ralo e um círculo atrator,** que testam a cláusula de retorno primitivo e a contagem por
  imagem.

Três erros plausíveis não são pegos por nenhum teste: contar um conjunto infinito como zero, contar
só campos de grau exatamente n e mudar a convenção de grau. Nenhum deles consegue tornar
demonstrável uma cota inferior falsa.

**Como a prova funciona.** A prova se organiza em torno de `YuZengCertificate'`
(`lean/Hilbert16/YuZengTarget.lean`). Ele pede quatro aplicações de Poincaré locais na janela
`{0} × (0, 1)`. Os quatro intervalos são intervalos da coordenada `y` nessa janela:

    [34525, 34545]·10⁻⁷,  [58762, 58782]·10⁻⁷,  [30561, 30581]·10⁻⁶,  [444261, 444281]·10⁻⁷.

Cada aplicação `P` é a aplicação de primeiro retorno da janela, na coordenada `y`. Cada uma vem
com um `BracketCert`:
- uma troca de sinal de `P − id`;
- cotas de diferenças divididas;
- uma cota inferior para o tempo de retorno;
- um tubo de isolamento.

O certificado é provado como `yuZengCertificate'_holds`, a partir de `H16Num.yzC1_bracketCert`, …,
`H16Num.yzC4_bracketCert`. O teorema final aplica `four_le_hilbertNumber_two_of_cert`
(`lean/Hilbert16/YuZengMain.lean`) a ele.

O trabalho numérico é feito por geradores em Python não confiáveis (`cert/`). Eles emitem dados
de bolas diádicas como literais do Lean. Verificadores em Lean, provados corretos uma vez,
conferem esses dados de novo no núcleo com `decide +kernel`. Na ordem, eles conferem:
- passos de Taylor certificados;
- formas de pares afins e de ordem 2;
- cruzamentos de nível;
- diferenças divididas;
- a exclusão da janela (a órbita não encontra a janela antes do retorno);
- o tubo angular.

O ciclo 4 é conferido em nove trechos, por oito seções intermediárias. A órbita sai por
`y = 1, 10, 50`, cruza `x = 0` no alto e volta por `y = 50, 10` e `x = 4, 1`. Os corolários
quantitativos do ciclo 4 estão em `lean/Hilbert16/Ode/YuZengC4Bounds.lean`:
- `H16Num.yzC4_returnMap`: o intervalo de retorno e as cotas exatas de inclinação;
- `H16Num.yzC4_returnMap_rounded`;
- `H16Num.yzC4_fixedPoint`: o ponto fixo está num intervalo de largura de cerca de 2·10⁻¹⁰, é
  único, e o ciclo encontra a janela exatamente ali.

**Uma rota anterior.** Uma rota anterior, pelo sistema de Shi, foi abandonada. O motivo
registrado para passar aos parâmetros de Yu e Zeng é que, com os parâmetros do sistema de Shi
dados por Galias e Tucker (λ = −10⁻²⁰⁰, ε = −10⁻⁵²), a computação em ponto flutuante perde
precisão. Além disso, o enunciado do certificado anterior era falso. Na biblioteca,
`not_oldShiPoincareCertificate` (`lean/Hilbert16/OldShiCertificate.lean`) prova isso para o
sistema de Shi, e `lean/Hilbert16/PoincareFlaw.lean` prova o mesmo para o primeiro alvo de
Yu–Zeng. Essa rota não faz parte desta versão.

## Trabalhos relacionados

Qin e Sun (2026, arXiv:2610.12218) formalizaram em Lean cotas inferiores explícitas para H(d) em
graus altos (d ≥ 31); o lema de cruzamento angular em `lean/Hilbert16/Ode/Angular.lean` segue a
ideia deles, com uma prova independente.

Liu, Qin e Sun (2026, arXiv:2611.37789) provam que H(D) cresce pelo menos como uma potência de D com
expoente maior que 2: H(D) ≥ 343^(−2,221004) · D^2,221004 para todo D ≥ 343. O artigo vem com uma
formalização em Lean 4 (<https://github.com/AscendFoam/hilbert16-power-lower-bound-lean>), que não
verificamos. Os ciclos limite deles são hiperbólicos, e a condição de isolamento é a mesma usada
aqui: toda órbita periódica contida numa vizinhança.

## O que foi verificado, e por quem

Foram verificados cinco exports. O veredito de um verificador só vale para um teorema se o export
contiver esse teorema.
- **Export final:** o fecho só de `four_le_hilbertNumber_two` (`leanexport`, NDJSON 3.1.0):
  - 392 068 407 bytes e 87 000 declarações;
  - SHA-256 `521275ddfb85679da3ddd30a233daf8f59220c2f9e1d705f4737a80efec424e9`.

  **Foi reproduzido em duas plataformas**: builds do zero no macOS e no Linux deram o mesmo
  arquivo, byte a byte.
  - Os dois builds foram de árvores um pouco diferentes: a do Linux era a anterior, sem o módulo
    dos corolários do ciclo 4.
  - O fecho do teorema final é o mesmo nas duas, a menos de uma linha de docstring.
  - Os dois usam a mesma toolchain e o mesmo cache do Mathlib.

  Isso é reprodução entre plataformas, não uma implementação independente.
- **Export da solução** (`solution.ndjson`). Contém:
  - os três teoremas finais;
  - todas as declarações do export final;
  - quatro declarações primitivas da biblioteca central do Lean que o export lista explicitamente
    (`Nat.lor`, `Nat.xor`, `String.mk` e um auxiliar dela).

  Tem 87 006 declarações. SHA-256
  `9c3b653fe99434f3ea974be793adc5c0379b1cb5b38cccff17ec07ad3ef10b41`.
- **Export de sanidade** (`sanity.ndjson`): o fecho dos 19 teoremas de sanidade:
  - 28 850 declarações;
  - SHA-256 `4756256df7d6d1020897a3433b8238f13420f368d04a9f903040e5dad4ca9231`.
- **Export dos corolários do ciclo 4** (`c4bounds.ndjson`): o fecho de `H16Num.yzC4_returnMap` e
  `H16Num.yzC4_fixedPoint`:
  - 61 117 declarações;
  - SHA-256 `881dbfd40ea13283badd0bc1db08ad4ca608016f79635a009ef46cf811f9b808`.
- **O export robusto** é o fecho dos 26 teoremas listados em `cert/robust_names.txt`: os resultados
  pelas outras definições, os controles e os mutantes.
  - Tamanho e hash: 399 079 173 bytes, 87 639 declarações, SHA-256
    `fb69941fbc1b3ebfd52ebaeb29036f49bf00ee7d6595e704f55e8c233f1f4747`. Os builds limpos no Mac e
    no Linux o produziram idêntico, byte a byte.
  - Veredictos: os sete verificadores externos o aceitaram. Seis rodaram no Mac; o `lake check` em
    sandbox rodou no Linux. Os detalhes estão no registro de verificação, §17.

  O export principal não mudou. Ele foi reconstruído para a v1.1.0 e saiu idêntico, byte a byte
  (`521275dd…24e9`).

<details>
<summary>Todas as verificações: ferramenta, export, plataforma e resultado</summary>

| verificação | sobre | onde | resultado |
|---|---|---|---|
| `lake build Hilbert16`: o núcleo do Lean confere todas as provas, inclusive as verificações de certificado com `decide +kernel` | a biblioteca | Mac (build de referência do zero da árvore anterior ao congelamento, 575 módulos) e Linux (do zero, 575 módulos da árvore um pouco anterior) | tudo OK |
| `#print axioms` dos teoremas finais e dos quatro certificados de intervalo (`lean/Hilbert16/AxiomAuditMain.lean`) | a biblioteca | Mac e Linux | só `propext`, `Classical.choice`, `Quot.sound` (`cert/axiom_audit_m8.txt`) |
| `#print axioms` dos 19 teoremas de sanidade (`cert/sanity_axiom_audit.lean`) | os módulos de sanidade | Mac | só `propext`, `Classical.choice`, `Quot.sound` (`cert/sanity_axiom_audit.txt`) |
| `cert/check_no_sorry.py --lean --tests`: o fecho de importação da raiz, os testes negativos e os módulos de sanidade não têm `sorry`, `native_decide`, axioma extra, desligamento do núcleo nem metaprogramação; todo outro módulo versionado é listado e classificado | os fontes | Mac; na v1.1.0, Mac e Linux | OK |
| testes negativos: certificados errados de propósito são rejeitados (`lean/Hilbert16/Tests/`) | a biblioteca | Mac | feitos: ciclos 1 a 3 (`NegativeC123`) e ciclo 4 (`NegativeC4`) |
| `con-ron`, `con-leche` (`--verified`) | export final | Mac e Linux | **aceito**, 87 000 declarações. No Linux, o con-ron rodou sozinho com `--jobs=1`; o con-leche rodou numa máquina separada na nuvem, com o export baixado do Zenodo |
| `nanoda` (lista de axiomas imposta) | export final | Mac e Linux | **aceito**, rc 0, 88 981 declarações pela contagem dele nas duas |
| `leanchecker`, `leanchecker-paranoid`, `lean4lean` (não conferem axiomas, então só valem junto com a auditoria de axiomas) | export final | Mac e Linux | **aceito**. No Mac o código de saída do `leanchecker-paranoid` não foi observado; a mensagem de sucesso ficou registrada. No Linux ele saiu com rc 0. |
| `lake check --from-export` com sandbox | export final | Linux | **aceito**, rc 0, `sandboxed=True` |
| `con-ron`, `con-leche` (`--verified`) | export da solução | Mac | **aceito**, 87 006 declarações, rc 0 |
| `nanoda` | export da solução | Mac | **aceito**, rc 0, 88 987 declarações pela contagem dele |
| `lake comparator`: os três enunciados provados são iguais aos de um desafio escrito à parte (`lean/Challenge/YuZengChallenge.lean`); verificação de axiomas; verificação do núcleo num sandbox | export da solução | Linux | **aceito**, rc 0, `sandboxed=True` |
| `lake comparator` contra um segundo desafio escrito só com o Mathlib (`lean/Challenge/YuZengChallengeV3.lean`, uma cópia literal das definições de `Basic.lean`) | export da solução | Linux | **aceito**, rc 0, `sandboxed=True` |
| `con-leche` (`--verified`) | export de sanidade | Mac | **aceito**, 28 850 declarações, rc 0 |
| `nanoda` | export de sanidade | Mac | **aceito**, rc 0, 30 394 declarações pela contagem dele |
| `con-ron`, `con-leche` (`--verified`) | export dos corolários do ciclo 4 | Mac | **aceito**, 61 117 declarações, rc 0 |
| controles: `sorryAx` e uma prova errada são recusados por `con-ron`, `con-leche`, `nanoda` e `lake check`; `leanchecker`, `leanchecker-paranoid` e `lean4lean` aceitam `sorryAx` | exports pequenos de controle | Mac e Linux | feitos |
| controles do Comparator (`cert/negctl/toy/` e dois desafios alterados): a solução de brinquedo correta é aceita; as soluções de brinquedo com `sorry` e com axioma extra são recusadas na verificação de axiomas; a solução de brinquedo de outro enunciado é recusada na comparação de enunciados; a solução verdadeira contra um desafio com ε trocado (`neg_eps`) e contra um que afirma 5 em vez de 4 (`neg_five`) é recusada na comparação de enunciados | exports de brinquedo; export da solução | Linux, com sandbox | feitos: os seis como esperado, registrados com hashes |
| `lake build` dos dois alvos padrão, `Hilbert16` e `Hilbert16Robust` (v1.1.0) | a biblioteca | Mac (build limpo, 590 módulos) e Linux (do zero, 599 módulos) | tudo OK |
| `cert/check_new_modules.sh`: cada um dos 23 módulos da v1.1.0 compilado com `-DwarningAsError=true` | os módulos da v1.1.0 | Mac | "ALL 23 OK" |
| `#print axioms` dos 26 teoremas da v1.1.0 (`cert/robust_axiom_audit.lean`) | os módulos da v1.1.0 | Mac | só `propext`, `Classical.choice`, `Quot.sound` (`cert/robust_axiom_audit.txt`) |
| `cert/check_robust_frozen.py`: os dois arquivos-alvo, fixados antes das provas, e os cinco arquivos de controles e mutantes conferem com as cópias congeladas | os fontes da v1.1.0 | Mac | os sete idênticos |
| `con-ron`, `con-leche` (`--verified`), `nanoda`, `leanchecker`, `leanchecker-paranoid`, `lean4lean` | export robusto | Mac | **aceito**, rc 0 nos seis; 87 639 declarações pelo `con-ron` e pelo `con-leche` |
| `lake check --from-export` com sandbox | export robusto | Linux | **aceito**, rc 0, `sandboxed=True` |
| **revisão humana qualificada** das definições (`Basic.lean`) e dos enunciados finais | | | **pendente** |

</details>

Em resumo:
- `four_le_hilbertNumber_two` foi aceito no export final por seis verificadores externos no Mac
  (`con-ron`, `con-leche`, `nanoda`, `leanchecker`, `leanchecker-paranoid`, `lean4lean`) e, no
  Linux, pelo `lake check` com sandbox, pelo `leanchecker`, pelo `leanchecker-paranoid`, pelo
  `lean4lean`, pelo `nanoda`, pelo `con-ron` e pelo `con-leche`.
- Os três teoremas finais foram aceitos no export da solução pelo Comparator no Linux, contra os
  dois desafios, e por `con-ron`, `con-leche` e `nanoda` no Mac.
- Os 19 teoremas de sanidade foram aceitos no export de sanidade por `nanoda` e `con-leche` no
  Mac.
- Os 26 teoremas da v1.1.0 (`cert/robust_names.txt`) foram aceitos no export robusto pelos seis
  verificadores externos no Mac e pelo `lake check` com sandbox no Linux.

**Aritmética.** Os verificadores usam três implementações independentes de aritmética de números
grandes:
- GMP, pelo runtime do Lean;
- `num-bigint`, no nanoda;
- a do próprio con-ron.

Cada um dos três teoremas finais foi aceito por verificadores das três. A concordância entre eles
ainda depende da lógica do Lean, dos três axiomas, de um export fiel do teorema e das definições
pretendidos e da execução correta nas máquinas de verificação. Os exports contêm literais grandes:
o export final tem 178 419 literais Nat, dos quais 161 464 acima de 2⁶³; o maior tem 701 bits.

As contagens de declarações diferem: o export tem 87 000 registros, o `lean4lean` conta 86 997 e
o `nanoda` 88 981 no export final. A diferença está na unidade de contagem, não no que é
conferido.

**Os dois núcleos.** Os exports foram aceitos pelo con-leche, uma implementação do núcleo do Lean
com prova de consistência relativa, e pelo con-ron, um port em Rust cujas execuções bem-sucedidas
se relacionam com a aceitação pelo con-leche por provas de refinamento de correção parcial, numa
só direção, via Aeneas, sob hipóteses documentadas (não é uma verificação de alta garantia).

Detalhes de cada execução: [registro de verificação](notes/VERIFICATION.md) (em inglês).

> [!WARNING]
> **Limites.**
> - **O desafio não é totalmente independente da prova.**
>   - Foi escrito pelo GrokBot, um agente de IA, que também escreveu as definições e parte da prova.
>     Por isso não é uma verificação independente quanto à autoria: ele fixa enunciados e
>     coeficientes.
>   - As sete definições do sistema foram copiadas de `ShiFamily.lean`, porque o Comparator compara
>     termos do núcleo.
>   - O primeiro enunciado segue um rascunho privado do manuscrito, escrito por um agente, cuja
>     versão não está registrada. Os outros dois seguem uma especificação repassada pelo
>     responsável pelo projeto.
> - **O Comparator fixa enunciados e coeficientes, mas não mostra que as definições de `Basic.lean`
>   significam o que deveriam.**
> - **Os teoremas de sanidade e os testes de mutação também não resolvem isso.** Eles testam
>   propriedades escolhidas e erros escolhidos. Os resultados em `lean/Hilbert16/Robust/` mostram
>   que a cota vale por outras três definições comuns. Nenhuma dessas definições foi revista por um
>   especialista também.
> - **As definições e os enunciados aguardam revisão humana qualificada.**
> - **É uma prova conferida por computador de uma cota inferior já conhecida.** Não é H(2) = 4, nem
>   uma solução do 16º problema de Hilbert.

A prova e as verificações foram escritas por agentes de IA, sob a direção de Ricky Alves; os
papéis deles e os limites do que fizeram estão em [`AI_CONTRIBUTIONS.md`](AI_CONTRIBUTIONS.md) (em
inglês). A confiança no resultado depende das verificações acima, não de quem escreveu a prova.

## O que ainda está pendente

- A revisão humana qualificada das definições, dos enunciados e do manuscrito.

> [!NOTE]
> Até a revisão humana ficar pronta, cite como prova assistida por computador **em revisão**, não
> como resultado revisado por pares.
> As versões arquivadas, com os exports e as evidências das verificações, estão no Zenodo: [10.5281/zenodo.24703212](https://doi.org/10.5281/zenodo.24703212) (todas as versões; a mais recente, v1.1.1, é [10.5281/zenodo.24990445](https://doi.org/10.5281/zenodo.24990445)).

## Como conferir por conta própria

> [!WARNING]
> Na maioria das máquinas, um `lake build` simples abre processos demais, de 3–4 GB cada, ao mesmo tempo.

Use o build em camadas:
- `JOBS=5 SET=all bash cert/run_m5_c12_mac.sh` compila todos os módulos da biblioteca, inclusive
  os testes e os módulos de sanidade, na ordem de importação, poucos processos por vez. Ele precisa
  de `gtimeout` (GNU coreutils) ou `timeout`.
- A variante para Linux é `cert/m8_clean_build_linux.sh`.

O procedimento está no [registro de verificação](notes/VERIFICATION.md). Os caminhos abaixo
supõem o diretório padrão do elan, `~/.elan`.

<details>
<summary>Sequência completa de comandos: build, auditorias, export e núcleos</summary>

```bash
cd lean
lake exe cache get                      # .olean do Mathlib
lake build Hilbert16                    # pesado: horas, vários GB por processo (veja acima)
lake env lean Hilbert16/AxiomAuditMain.lean
lake build Hilbert16.Sanity.Definitions Hilbert16.Sanity.YuZengExplicit Hilbert16.Sanity.OneCycle
lake env lean ../cert/sanity_axiom_audit.lean
lake build Hilbert16Robust              # v1.1.0: outras definições, controles e mutantes
lake env lean ../cert/robust_axiom_audit.lean
lake build Hilbert16.Tests.NegativeC123 Hilbert16.Tests.NegativeC4   # necessário para o --tests abaixo
cd .. && python3 cert/check_no_sorry.py --lean --tests
python3 cert/check_sanity_frozen.py
python3 cert/check_robust_frozen.py
# export e núcleos independentes
cd lean && lake env leanexport Hilbert16.YuZengFinal -- four_le_hilbertNumber_two > final.ndjson
shasum -a 256 final.ndjson
python3 ../cert/ndjson_axioms.py final.ndjson --allow propext,Classical.choice,Quot.sound
~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/con-ron --verified --jobs=8 final.ndjson
~/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/con-leche --verified --jobs=8 final.ndjson
lake check --from-export final.ndjson   # só no Linux (precisa do bwrap)
lake env leanexport Hilbert16Robust -- $(cat ../cert/robust_names.txt) > robust.ndjson   # bash
# as mesmas verificações em robust.ndjson; o SHA-256 é fb69941fbc1b3ebfd52ebaeb29036f49bf00ee7d6595e704f55e8c233f1f4747 (notes/VERIFICATION.md, seção 17)
```

</details>

**Dados do ciclo 4 e pré-verificações em Python.** Os dados do ciclo 4 são `cert/c4_leg{n}.jsonl`
para os trechos 1 e 4 a 9, e `cert/m6_c4_leg{2,3}.jsonl` para os trechos 2 e 3. São registros do
gerador não confiável. `cert/check_c4_legs_jsonl.py` e `cert/check_c4_slice_jsonl.py` os conferem
contra os literais do Lean.

`cert/c4_tube_precheck.py` e `cert/c4_windowgen_precheck.py` são pré-verificações em Python, não
confiáveis, usadas antes do build do Lean para escolher os parâmetros do gerador. **Não fazem
parte da prova**: as condições de que a prova depende são conferidas pelo núcleo do Lean
(`tubeOK`, `legWinOK`, `winGenB`). Com os dados acima, as duas passam:
- a pré-verificação do tubo: nenhuma caixa falha no teste de W₁, e a menor margem relativa é
  0,07% (trecho 2, passo 32);
- a pré-verificação do windowGen: os nove trechos passam, e o produto das inclinações está em
  [8,02·10⁻⁵, 1,554·10⁻⁴].
