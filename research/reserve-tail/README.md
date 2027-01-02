# Sobrevivência por direção e custo quadrático

Continuação do GoN #351, commit 7a859da. A etapa n usa reservas antigas wᵢ positivas, excedente novo C positivo e majorantes uᵢ dos cruzamentos depois da síntese. Defina gᵢ = uᵢ²/(wᵢ C) e Γ = Σ gᵢ. Os custos são os do critério suficiente do #349, nas coordenadas de teste.

## Produto e somabilidade

Para perdas 0 ≤ qₙ < 1, `survives` prova que os produtos parciais de (1−qₙ) têm um piso estritamente positivo se e somente se Σ qₙ converge. A volta separa um prefixo finito de uma cauda com soma inferior a 1/2 e aplica #351. A ida usa (1+Σ qₙ) Π(1−qₙ) ≤ 1 nos prefixos. O resultado caracteriza a garantia pelo produto. A reserva efetiva pode superar a garantia. Com qₙ = √Γₙ recuperamos a pergunta inicial para a fração comum.

## Uma regra com perdas diferentes

Escolha 0 < r,b < 1, pesos fixos 0 < aᵢ ≤ 1 por direção e uma sequência positiva somável eₙ, por exemplo 2^(−n−10). A partir de seu nascimento cada direção conserva o mesmo índice. Em cada etapa use

    qᵢ = min(r, gᵢ/aᵢ + eₙ).
    Γ/r + Σ aᵢ ≤ b.

O termo eₙ permite gasto estritamente positivo mesmo quando uᵢ é zero. Como gᵢ/qᵢ ≤ gᵢ/r + aᵢ, o teorema `plan` obtém gastos admissíveis no #351. Cada direção retém ao menos (1−qᵢ)wᵢ e a nova recebe ao menos (1−b)C. Os limites r,b < 1 são usados para interpretar o resultado como retenção positiva.

Fixe uma direção i e conte o tempo a partir da sua criação. Para 0 ≤ gᵢ,ₙ ≤ 1, `quadratic` prova

    inf_N Π_{n<N}(1−qᵢ,ₙ) > 0   ⇔   Σₙ gᵢ,ₙ < ∞.

O limite g ≤ 1 decorre do orçamento acima. A constante aᵢ pode ser pequena e o piso resultante depende da direção. A prova não fornece um piso simultâneo uniforme em i. Os g dependem da reserva em evolução. Para uma alternativa sem w no denominador, `floor_test` garante wₙ ≥ L se wₙ ≤ M e toda soma parcial de uₙ²/(a Cₙ) + eₙ M for ≤ w₀−L. Pode-se reiniciar esse teste após um prefixo certificado.

## Exemplo e dados

Com i a partir de 1, tome aᵢ = 1/(4i(i+1)), r=1/2, b=2/5. Os pesos somam no máximo 1/4 por telescopagem. Portanto Γ ≤ 3/40 basta em qualquer dimensão. No exemplo abstrato gᵢ,ₙ = 1/16 para i=n e zero nas outras direções, cada linha tem só um termo e Γ=1/16 em toda etapa. A regra comum perde 1/4 para sempre. A nova regra preserva uma fração positiva por linha. Os lemas moving, moving_total e common_fails verificam os ingredientes desse exemplo, que não é uma identificação da fonte.

NinthTail.lean verifica por redução racional no kernel o orçamento de 8 para 9 nas caixas originais do #349. Aqui Σ aᵢ = 2/9. Em H, Γ ≈ 0,00687444 e o lado esquerdo ≈ 0,23597111. Em K, Γ ≈ 0,07184479 e o lado esquerdo ≈ 0,36591180. Nos dois setores, as posições 7 e 8 juntas respondem por mais de 99,99% de Γ (`edge_check`). A observação sugere medir decaimento por idade n−i. Uma envoltória somável nessa idade, com soma ≤ 3/40, bastaria para os dois testes sob esta escolha de parâmetros. Não se extrapola a medição finita para outras ordens. Não há nova certificação H10/K10, nem prova independente por C3.

## Reprodução

Na raiz do GoN, com Lean 4.32.0, Mathlib e saídas pré-compiladas dos PRs anteriores, execute

    bash research/reserve-tail/check.sh CSA GON_CACHE CSA_CARRIER OUT_349 OUT_347 OUT_346 OUT_345

O script recompila Memory.lean do #351 e os dois módulos desta pasta, trata avisos como erros e audita os axiomas de cada arquivo. NineMargin.olean vem da compilação dirigida do #349.
