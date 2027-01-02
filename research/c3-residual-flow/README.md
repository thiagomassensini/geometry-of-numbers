# Transporte do resíduo C3 pela recorrência Green

Sobre #354. O objetivo é avaliar o custo de atualizar uma direção congelada sem construir a correção ótima. Os números abaixo são intervalares, no extremo λ=1. As hipóteses analíticas da fonte C3/48 e do resto Gamma são as mesmas de #353 e #354.

## Do resíduo à soma de custos

Para uma direção congelada P de grau n−1, use o funcional completado L_s, s=0 ou 1. A energia c é L_s(P²). Nos graus menores que n−1, seja p_j a família mônica ortogonal para L_s, de normas quadradas D_j positivas. A projeção sobre esse prefixo consome

    E = Σ_{j=0}^{n−2} R_j(0)²/D_j,      R_j(k) = L_s(t^k p_j P).
    pivô na escala congelada = c − E.

Com a convenção oposta para a correção, o resíduo muda de sinal e o custo é idêntico. Para a equação A x* = b e a previsão x₀, E = rᵀ A⁻¹ r, r = b−A x₀. Em particular o produto com a ação anterior precisa acompanhar a alteração da coluna. Nenhuma positividade da cabeça é exigida para isso. Uma coluna congelada arredondada pode conservar resíduo de cabeça. O experimento mede o custo efetivo dessa coluna.

A série normalizada f₀(z) = Σ h_j z^j / h₀ usa os momentos completados. Extraímos os coeficientes de Green na carta de Stieltjes via f_j = 1/(1−κ_{j+1} z f_{j+1}), f_j(0)=1. O sinal corresponde à variável de momentos. Tomamos κ₀=0. Com l=2j+s a contração de dois passos dá

    α_j = κ_l + κ_{l+1},   β_j = κ_l κ_{l−1} (j>0),   β₀=0.
    D₀=h_s,   D_j=β_j D_{j−1} (j>0).
    R_{j+1}(k) = R_j(k+1) − α_j R_j(k) − β_j R_{j−1}(k).

A última avaliação só precisa de D_{n−2} e das transferências anteriores. O código pré-calcula uma tabela para várias ordens e confere seus coeficientes contra uma segunda recorrência de momentos deslocados. O controle LDL em todas as colunas fica separado da leitura. A série Green é extraída dos momentos da fonte completada. Não se alega uma derivação direta das razões pelos fluxos integrais E_j e O_j.

R₀ é lido separadamente na cabeça e na variação logarítmica pelo Wronskiano do #354. Ambos são transportados pelos mesmos α e β completados. Para x e y resultantes, o custo usa (x+y)²/D. As quatro parcelas x², xy, yx e y² divididas por D são verificadas e guardadas. São canais do resíduo polarizado. A identificação termo a termo com os canais nativos de Bézout permanece aberta.

## Resultados e teste de truncamento

Cortes 128, 256, 512 e 1200. Em cada corte as propostas usam só a cabeça, com pontos médios diádicos ou 35 e 50 casas decimais. Os 552 casos de ordens 2–24 a 2200 bits e as 192 extensões 25–32 a 3600 bits deram pivôs positivos com interseção intervalar com o LDL da fonte histórica de 8500 bits. A execução de 32 recalcula também as ordens menores. A aritmética dos pontos médios pode alterar as colunas entre precisões. São comparações de rotas de cálculo da mesma fonte.

| M=1200, n=17, 50 casas | c | E | c−E | E/c |
|---|---:|---:|---:|---:|
| H | 0,0031155530 | 0,0013280727 | 0,0017874803 | 42,62719% |
| K | 1,1444562025 | 1,1444440588 | 0,0000121437 | 99,99894% |

Seja k o número de pivôs positivos consecutivos da cabeça antes da primeira falha. A próxima diagonal da cabeça é negativa. Após observar os dados até 24, testamos a janela de índices k−1,k,k+1 em numeração iniciada em 1, restrita ao prefixo disponível.

- Para n>k até 24, o pico ocorre na janela em 240/240 casos. Mesmo assim o custo omitido excede o pivô em 210 deles.
- De 25 a 32, a janela contém o pico em 183/192 casos. As nove exceções são H, M=512, n=30,31,32, nas três variantes. k=14, pico 16. Na ordem 31 a janela capta apenas cerca de 0,495% do custo. O custo omitido excede o pivô nas 192 extensões.
- Uma soma parcial fornece limite superior para o pivô. A prova de sinal exige também um limite superior do custo omitido. O tamanho da janela não pode ser escolhido só pelo pico. Quando a razão E/c arredonda a um, consulte a coluna pivot, calculada antes da impressão.

## Alcance formal e reprodução

Residual.lean usa Frozen.lean. Demonstra contração algébrica, linearidade da transferência, polarização, leitura na base ortogonal sob hipóteses explícitas, custo da direção congelada, completamento de quadrado e condição suficiente para truncamento. Não formaliza a construção da base a partir da C3, os dados Arb ou positividade em ordem arbitrária.

Em Lean 4.32.0 com Mathlib e python-flint 0.8.0, nesta pasta

    bash check.sh CAMINHO_CSA
    bash reproduce.sh ARQUIVO_DE_MOMENTOS_DO_353

Sem o segundo argumento de arquivo, reproduce.sh reconstrói a fonte. Os arquivos steps.csv e channels.csv usam n e j iniciados em 1. head e return são as leituras residuais antes do quadrado. outside_over_pivot compara o custo omitido ao saldo, e abs_gap_if_mixed_dropped registra o módulo da soma dos dois termos mistos. A pasta holdout contém a execução até 32. stats.py lê as tabelas impressas com os respectivos raios.
