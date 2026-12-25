#include <iostream>
#include <algorithm>
#include <vector>
using namespace std;

int main() {

    int n_test;
    cin >> n_test;

    for(int i = 0; i < n_test; i++) {
        int n, k;
        cin >> n >> k;

        vector<int> nums(n);
        for(int i = 0; i < n; i++)
            cin >> nums[i];
        
        int prev = 0, ans = 0;

        for(int x: nums) {
            ans = max(ans, x - prev);
            prev = x;
        }

        ans = max(ans, 2 * (k - prev));

        cout << ans << endl;
    }

    return 0;
}