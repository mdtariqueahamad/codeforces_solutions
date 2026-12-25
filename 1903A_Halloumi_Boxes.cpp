#include <iostream>
#include <vector>
using namespace std;

class Solution {

    bool alreadySorted(vector<int> &nums) {

        for(int i = 1; i < nums.size(); i++) {
            if(nums[i-1] > nums[i]) return false;
        }

        return true;
    }

public:

    vector<bool> solve(vector<vector<int>> &nums, vector<int> &maxOperation, int n) {

        vector<bool> ans(n);

        for(int i = 0; i < n; i++) {
            if(alreadySorted(nums[i])) {
                ans[i] = true;
                continue;
            }

            ans[i] = maxOperation[i] > 1;
        }

        return ans;
    }
};
int main() {

    int n;
    cin >> n;

    vector<vector<int>> nums(n);
    vector<int> maxOperation(n);

    for(int i = 0; i < n; i++) {

        int m;
        cin >> m >> maxOperation[i];
        nums[i].resize(m);

        for(int j = 0; j < m; j++) 
            cin >> nums[i][j];
    }

    Solution obj;
    vector<bool> ans = obj.solve(nums, maxOperation, n);

    for(const bool &x: ans) {
        if(x) cout << "YES";
        else cout << "NO";
        cout << endl;
    }

    return 0;
}